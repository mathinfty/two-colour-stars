import Mathlib

/-!
Analytic estimate for the last step of a two-coloured star extremiser.

The main lemma uses the tangent exponential bound on the log-concave
factor of the curvature.  The constants are certified over the reals,
including the exponential integral.  This file does not formalise the
compactness or graphon arguments.
-/

noncomputable section
open Real Set MeasureTheory
namespace StarCurvature

private lemma exp_at_k : 405 / 100 < Real.exp (7/5) ∧ Real.exp (7/5) < 406 / 100 := by
  have l := Real.sum_le_exp_of_nonneg (x := 7/5) (by norm_num) 7
  have h := Real.exp_bound' (x := 7/10) (by norm_num) (by norm_num) (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at l h
  constructor
  · linarith
  · rw [show (7:ℝ)/5 = 7/10+7/10 by norm_num, Real.exp_add]
    have h₂ : Real.exp (7/10) ≤ 2014/1000 := by linarith
    have h₃ := mul_self_le_mul_self (le_of_lt (Real.exp_pos _)) h₂
    linarith

/-- An exact degree-five minorant, with a polynomial certificate on either
side of one. -/
theorem left_envelope (z : ℝ) (hz : 0 ≤ z) :
    2*z*(1+z) < Real.exp (7/5*z) := by
  have l := Real.sum_le_exp_of_nonneg (x := 7/5*z) (by positivity) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at l
  let q := (16807*z^3 + 93639*z^2 + 341971*z + 207803) / 375000
  have q0 : 0 ≤ q := by unfold q; positivity
  have h : 0 < (z-1)^2*q + (167197-151365*z)/375000 := by
    by_cases h₁ : z ≤ 1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) q0) (by linarith)
    · have q1 : 1 ≤ q := by
        unfold q
        linarith [pow_nonneg hz 2, pow_nonneg hz 3]
      have h₂ := mul_le_mul_of_nonneg_left q1 (sq_nonneg (z-1))
      nlinarith [sq_nonneg ((z-1) - 151365/750000)]
  unfold q at h
  linarith

private def kernel (H z : ℝ) := (H-z)*(1-z)*Real.exp (7/5*z)

private def primitive (H z : ℝ) :=
  ((H-z)*(1-z)*(5/7) + (H+1-2*z)*(5/7)^2 + 2*(5/7)^3)*Real.exp (7/5*z)

private lemma primitive_deriv (H z : ℝ) :
    HasDerivAt (primitive H) (kernel H z) z := by
  have i := hasDerivAt_id' z
  have l := ((i.const_sub H).mul (i.const_sub 1)).mul_const ((5:ℝ)/7)
  have r := (((i.const_mul 2).const_sub (H+1))).mul_const (((5:ℝ)/7)^2)
  have d := (((l.add r).add_const (2*((5:ℝ)/7)^3))).mul ((i.const_mul ((7:ℝ)/5)).exp)
  unfold primitive kernel
  convert d using 1
  simp only [Pi.mul_apply, Pi.add_apply]
  ring

theorem right_envelope (H : ℝ) (hH : 1 ≤ H) :
    2 * (∫ z in (0:ℝ)..1, kernel H z) < H^2 := by
  have cont : Continuous (kernel H) := by unfold kernel; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive H) (fun x _ => primitive_deriv H x) (cont.intervalIntegrable _ _)]
  obtain ⟨lo, hi⟩ := exp_at_k
  unfold primitive
  rw [mul_zero (7/5:ℝ), Real.exp_zero, mul_one (7/5:ℝ)]
  have h₁ : 0 < 2 - 2 * ((Real.exp (7/5) - 1 - 7/5)*25/49) := by linarith
  have h₂ := mul_nonneg (sub_nonneg.mpr hH) h₁.le
  nlinarith [sq_nonneg (H-1)]

/-- An integration-by-parts formula for a secant slope. -/
lemma secant_gap {f F g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (F x) x)
    (hF : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g) (a b : ℝ) :
    (∫ x in a..b, (b-x)*g x) = f b - f a - (b-a)*F a := by
  have hco : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ => b-x) (u' := fun _ => (-1:ℝ)) (v := F) (v' := g)
    (a := a) (b := b) (fun x _ => by simpa using (hasDerivAt_id' x).const_sub b)
    (fun x _ => hF x) (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  rw [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (fun x _ => hf x) (hco.intervalIntegrable _ _)]
  ring

/- The two estimates below are formulated in the original variable so that
the cancellation of length factors in the secant identity is explicit. -/
private lemma left_integral {g : ℝ → ℝ} {s t L : ℝ}
    (hst : s < t) (hL : 0 < L) (hg : Continuous g) (hgt : 0 < g t)
    (htan : ∀ x ∈ Icc s t, g x ≤ g t * (1 + (t-x)/L) *
      Real.exp (-(7/5 * ((t-x)/L)))) :
    (∫ x in s..t, (t-x)*g x) < (t-s) * (L * g t/2) := by
  have hpt (x : ℝ) (hx : x ∈ Icc s t) : (t-x)*g x < L * g t/2 := by
    let z := (t-x)/L
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx.2) hL.le
    have hxz : t-x = L*z := by
      unfold z
      field_simp
    have e := left_envelope z hz
    have c : z * (1+z) * Real.exp (-(7/5*z)) < 1/2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      linarith
    have b : g x ≤ g t * (1+z) * Real.exp (-(7/5*z)) := htan x hx
    calc
      (t-x)*g x ≤ (t-x)*(g t * (1+z) * Real.exp (-(7/5*z))) :=
        mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hx.2)
      _ = L*g t*(z*(1+z)*Real.exp (-(7/5*z))) := by rw [hxz]; ring
      _ < L*g t*(1/2) := mul_lt_mul_of_pos_left c (by positivity)
      _ = _ := by ring
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun x => (t-x)*g x) (g := fun _ => L*g t/2) hst (by fun_prop)
    continuousOn_const (fun x hx => (hpt x ⟨hx.1.le,hx.2⟩).le)
    ⟨t, ⟨hst.le, le_rfl⟩, hpt t ⟨hst.le, le_rfl⟩⟩
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh

private lemma right_integral {g : ℝ → ℝ} {t L D : ℝ}
    (hL : 0 < L) (hD : t+L ≤ D) (hg : Continuous g) (hgt : 0 < g t)
    (htan : ∀ x ∈ Icc t (t+L), g x ≤ g t * (1 - (x-t)/L) *
      Real.exp (7/5 * ((x-t)/L)))
    (hneg : ∀ x ∈ Icc (t+L) D, g x ≤ 0) :
    2 * (∫ x in t..D, (D-x)*g x) < (D-t)^2 * g t := by
  let F : ℝ → ℝ := fun x => (D-x)*g x
  have cf : Continuous F := by unfold F; fun_prop
  have htail : (∫ x in (t+L)..D, F x) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ : ℝ => (0 : ℝ))
      hD (cf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun x hx => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) (hneg x hx))
    simpa using h
  let H := (D-t)/L
  have hH : 1 ≤ H := by unfold H; rw [le_div_iff₀ hL]; linarith
  have heq : D-t = L * H := by unfold H; field_simp
  have hi : (∫ z in (0:ℝ)..1, F (t+L*z)) ≤
      ∫ z in (0:ℝ)..1, (L*g t) * kernel H z := by
    apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable
      (by fun_prop) _ _) (Continuous.intervalIntegrable (by unfold kernel; fun_prop) _ _)
    intro z hz
    have hz0 := hz.1
    have hz1 := hz.2
    have hx : t+L*z ∈ Icc t (t+L) :=
      ⟨by nlinarith, by nlinarith⟩
    have ht := htan _ hx
    rw [show (t+L*z-t)/L = z by field_simp; ring] at ht
    have hy : 0 ≤ D-(t+L*z) := sub_nonneg.mpr (hx.2.trans hD)
    unfold F kernel
    apply (mul_le_mul_of_nonneg_left ht hy).trans
    rw [show D-(t+L*z) = L*(H-z) by linarith]
    exact le_of_eq (by ring)
  rw [intervalIntegral.integral_comp_add_mul F hL.ne' t,
      intervalIntegral.integral_const_mul, smul_eq_mul, mul_zero, add_zero, mul_one] at hi
  have hi' := (inv_mul_le_iff₀ hL).mp hi
  have hk := mul_lt_mul_of_pos_left (right_envelope H hH) (show 0 < L^2*g t by positivity)
  change 2 * (∫ x in t..D, F x) < _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable t (t+L)) (cf.intervalIntegrable (t+L) D), heq]
  linarith

/-- The common secant gap estimate, stated with the exponential tangent
bound on the factor of the second derivative.  The hypotheses distinguish
the two intervals even if the right endpoint is the inflection point. -/
theorem common_gap {f F g : ℝ → ℝ} {s t p D K B : ℝ}
    (hf : ∀ x, HasDerivAt f (F x) x) (hF : ∀ x, HasDerivAt F (g x) x)
    (hg : Continuous g) (hst : s < t) (htp : t < p) (hpD : p ≤ D)
    (hgt : 0 < g t)
    (htan : ∀ x ∈ Icc s p, g x ≤ g t * (1 - (x-t)/(p-t)) *
      Real.exp (K*((x-t)/(p-t))))
    (hneg : ∀ x ∈ Icc p D, g x ≤ 0)
    (hleft : (f t-f s)/(t-s) - F s = B)
    (hright : (f D-f t)/(D-t) - F t = B) :
    2*B < (D-t)*g t := by
  have hL := sub_pos.mpr htp
  rcases le_total (7/5:ℝ) K with hk | hk
  · have ht : ∀ x ∈ Icc s t, g x ≤ g t * (1 + (t-x)/(p-t)) *
        Real.exp (-(7/5 * ((t-x)/(p-t)))) := by
      intro x hx
      have hz := div_nonneg (sub_nonneg.mpr hx.2) hL.le
      have h := htan x ⟨hx.1, hx.2.trans htp.le⟩
      rw [show x-t = -(t-x) by ring, neg_div, sub_neg_eq_add, mul_neg] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hk hz))
    have hl := left_integral hst hL hg hgt ht
    rw [secant_gap hf hF hg] at hl
    have h₁ := sub_pos.mpr hst
    have hb := (div_eq_iff h₁.ne').mp (sub_eq_iff_eq_add.mp hleft)
    have h₂ : 2*B < (p-t)*g t := by
      apply lt_of_mul_lt_mul_left _ h₁.le
      linarith
    exact h₂.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_right hpD t) hgt.le)
  · have ht : ∀ x ∈ Icc t (t+(p-t)), g x ≤ g t * (1 - (x-t)/(p-t)) *
        Real.exp (7/5 * ((x-t)/(p-t))) := by
      rw [show t+(p-t) = p by ring]
      intro x hx
      have hz := div_nonneg (sub_nonneg.mpr hx.1) hL.le
      have hz' : (x-t)/(p-t) ≤ 1 := by rw [div_le_iff₀ hL]; linarith [hx.2]
      apply (htan x ⟨hst.le.trans hx.1,hx.2⟩).trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hk hz)) (mul_nonneg hgt.le (sub_nonneg.mpr hz'))
    have hD : t+(p-t) ≤ D := by linarith
    have hn : ∀ x ∈ Icc (t+(p-t)) D, g x ≤ 0 := by
      rw [show t+(p-t) = p by ring]
      exact hneg
    have hr := right_integral hL hD hg hgt ht hn
    rw [secant_gap hf hF hg] at hr
    have h₁ := sub_pos.mpr (htp.trans_le hpD)
    have hb := (div_eq_iff h₁.ne').mp (sub_eq_iff_eq_add.mp hright)
    apply lt_of_mul_lt_mul_left _ h₁.le
    linarith

/- The tangent condition follows from the factorisation used for the
two-coloured star polynomial.  This statement allows any finite list
of positive affine factors, with arbitrary nonnegative integer powers. -/
theorem factored_gap {f F g : ℝ → ℝ} {s t p D B k : ℝ}
    {ι : Type*} [Fintype ι] (a b : ι → ℝ) (m : ι → ℕ)
    (hf : ∀ x, HasDerivAt f (F x) x) (hF : ∀ x, HasDerivAt F (g x) x)
    (hg : Continuous g) (hst : s < t) (htp : t < p) (hpD : p ≤ D)
    (hk : 0 < k)
    (hfac : ∀ x ∈ Icc s p, g x = k * (p-x) * ∏ i, (a i + b i*x) ^ m i)
    (hpos : ∀ x ∈ Icc s p, ∀ i, 0 < a i + b i*x)
    (hneg : ∀ x ∈ Icc p D, g x ≤ 0)
    (hleft : (f t-f s)/(t-s) - F s = B)
    (hright : (f D-f t)/(D-t) - F t = B) :
    2*B < (D-t)*g t := by
  have ht : t ∈ Icc s p := ⟨hst.le, htp.le⟩
  have hL := sub_pos.mpr htp
  have hgt : 0 < g t := by
    rw [hfac _ ht]
    exact mul_pos (mul_pos hk hL) (Finset.prod_pos fun i _ => pow_pos (hpos _ ht i) _)
  let rate := fun i => (m i : ℝ) * (b i / (a i + b i*t))
  apply common_gap (K := (p-t) * ∑ i, rate i) hf hF hg hst htp hpD hgt _ hneg hleft hright
  intro x hx
  have hm (i : ι) : (a i + b i*x)^m i ≤
      (a i + b i*t)^m i * Real.exp (rate i*(x-t)) := by
    have ht' := hpos _ ht i
    have hu := Real.add_one_le_exp (b i / (a i + b i*t) * (x-t))
    have hi : a i + b i*x ≤ (a i + b i*t) * Real.exp (b i / (a i + b i*t) * (x-t)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hu ht'.le)
      exact le_of_eq (by field_simp; ring)
    have hi' := pow_le_pow_left₀ (hpos _ hx i).le hi (m i)
    rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc] at hi'
    exact hi'
  have hi := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => pow_nonneg (hpos _ hx i).le (m i)) (fun i _ => hm i)
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul] at hi
  rw [hfac _ hx, hfac _ ht]
  apply (mul_le_mul_of_nonneg_left hi (mul_nonneg hk.le (sub_nonneg.mpr hx.2))).trans
  rw [show (p-t) * (∑ i, rate i) * ((x-t)/(p-t)) = (∑ i, rate i) * (x-t) by
    field_simp]
  generalize (∏ i, (a i + b i*t)^m i) = P
  exact le_of_eq (by field_simp; ring)

/-- Positivity of the reduced derivative at a stationary last step. -/
theorem last_step_positive {s t D B sec f't gₛ gt : ℝ}
    (hs : s < t) (hd : t < D) (hg : 0 ≤ gₛ) (hsec : sec < f't)
    (hB : 2 * B < (D-t)*gt) :
    0 < gt + (f't-sec)/(t-s) + ((t-s)*gₛ-2*B)/(D-t) := by
  have h₁ := div_pos (sub_pos.mpr hsec) (sub_pos.mpr hs)
  have h₂ : -gt < ((t-s)*gₛ-2*B)/(D-t) := by
    rw [lt_div_iff₀ (sub_pos.mpr hd)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) hg]
  linarith

#print axioms factored_gap
#print axioms last_step_positive
end StarCurvature

end

/-!
Sign of the rescaled negative second derivative in the uniqueness argument.
The formula for the derivative itself is checked in check_identities.py.
All estimates in this file are over the reals.
-/

noncomputable section
open Real
namespace SplitSign

private lemma taylor2 (t : ℝ) (ht : 0 ≤ t) : 1+t+t^2/2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma sq_minorant {r Q T b : ℝ} (hr : 0 < r) (h : b ≤ Q*T) :
    -(r * Q^2 / (4*(1+r))) ≤ r*((1+r)*T^2-b) := by
  rw [neg_le, le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hr.le (sq_nonneg (2*(1+r)*T-Q)),
    mul_nonneg (show 0 ≤ 4*r*(1+r) by positivity) (sub_nonneg.mpr h)]

private lemma reserve {r h w K : ℝ} (hw : 0 < w) (hw' : w < 1) (hr : 0 < r)
    (hh : 0 < h) (hK : K ≤ (1-w^2)/2)
    (hlog : 1-w+h/2 ≤ -Real.log r) :
    r * (2+(1-w)+(1-w)^2/2) ≤ 1+r ∧
    0 < 2*(1-w^2)*(1-r)/h-r*K ∧
    (w ≤ 1/2 → 5*r*(1-w)/2 ≤ 2*(1-w^2)*(1-r)/h-r*K) := by
  have hd : 0 < 1-w := by linarith
  have hw₂ : 0 < 1-w^2 := by nlinarith
  have hx := Real.exp_le_exp.mpr hlog
  rw [Real.exp_neg, Real.exp_log hr, le_inv_comm₀ (by positivity) hr] at hx
  have h₁ := (le_inv_comm₀ hr (Real.exp_pos _)).mp hx
  have h₂ := (le_div_iff₀ hr).mp (show 1+(1-w+h/2)+(1-w+h/2)^2/2 ≤ 1/r by
    rw [one_div]
    exact (taylor2 _ (by positivity)).trans h₁)
  have hb : r*(1+(1-w)+(1-w)^2/2) ≤ 1 := by
    nlinarith only [h₂, mul_nonneg hr.le (show 0 ≤ h/2 + (1-w)*h/2 + h^2/8 by positivity)]
  have hc : r*(1+h/2) ≤ 1 := by
    nlinarith only [h₂, mul_nonneg hr.le (show 0 ≤ (1-w)+(1-w+h/2)^2/2 by positivity)]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [sub_pos, lt_div_iff₀ hh]
    have h₃ : 0 < r*h*(1-w^2) := by positivity
    nlinarith only [h₃, mul_le_mul_of_nonneg_left hK (mul_nonneg hr.le hh.le),
      mul_le_mul_of_nonneg_left hc hw₂.le]
  · intro hsmall
    have h₃ : r*h*(2+(1-w)) ≤ 2*(1-r) := by
      nlinarith only [h₂, mul_nonneg hr.le (sq_nonneg (h-2)),
        mul_nonneg hr.le (sq_nonneg (1-w)), mul_le_mul_of_nonneg_left hsmall hr.le]
    have h₄ : (5:ℝ)/2 ≤ (1+w)*(3/2+(1-w)) := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ hh]
    nlinarith only [mul_le_mul_of_nonneg_left h₃ hw₂.le,
      mul_le_mul_of_nonneg_left hK (mul_nonneg hr.le hh.le),
      mul_le_mul_of_nonneg_left h₄ (show 0 ≤ r*h*(1-w) by positivity)]

private lemma large_w {w r x : ℝ} (hhalf : 1/2 ≤ w) (hw : w < 1)
    (hr : 0 < r) (hx : 0 ≤ x)
    (hb : r*(2+(1-w)+(1-w)^2/2) ≤ 1+r) :
    0 < (w+x)*(1+2*x) - r * (9/4*(1+x))^2 / (4*(1+r)) := by
  have hg : 0 < 4*w^2 - 14*w + 21 := by nlinarith [sq_nonneg w]
  have hw₀ : 0 < w := by linarith
  have ht : 81/64 < w * (2+(1-w)+(1-w)^2/2) := by
    nlinarith only [mul_nonneg (show 0 ≤ 2*w-1 by linarith) hg.le]
  have hk : 81/64*r < w*(1+r) := by
    nlinarith only [mul_lt_mul_of_pos_right ht hr, mul_le_mul_of_nonneg_left hb hw₀.le]
  have hh : w*(1+x)^2 ≤ (w+x)*(1+2*x) := by
    nlinarith only [hx, mul_nonneg (show 0 ≤ 2-w by linarith) (sq_nonneg x)]
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right hk (show 0 < (1+x)^2 by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+r by positivity)]

private lemma small_w {w r x : ℝ} (hw : 0 < w) (hhalf : w ≤ 1/2)
    (hr : 0 < r) (hx : 0 ≤ x)
    (hb : r*(2+(1-w)+(1-w)^2/2) ≤ 1+r) :
    0 < 5*r*(1-w)/2+(w+x)*(1+2*x) - r*(3+2*x)^2/(4*(1+r)) := by
  have hc : 0 < (w+5*r*(1-w)/2)*4*(1+r)-9*r := by
    have h0 : 0 < r+10*r^2 := by positivity
    have h1 : 0 < 2-2*r+5*r^2 := by nlinarith [sq_nonneg (r-1/5)]
    nlinarith only [mul_nonneg (show 0 ≤ 1-2*w by linarith) h0.le,
      mul_pos (show 0 < 2*w by positivity) h1]
  have hu : r*(2-w) ≤ 1 := by
    nlinarith only [hb, mul_nonneg hr.le (sq_nonneg (1-w))]
  have hl : 0 ≤ (1+2*w)*(1+r)-3*r := by nlinarith
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith only [hc, mul_nonneg hl hx, mul_nonneg (show 0 ≤ 2+r by positivity)
    (sq_nonneg x)]

/-- Sufficient conditions for the strict concavity of the scalar score.
Here x is the manuscript's ξ and T is the rescaled logarithmic derivative. -/
theorem scaled_positive {w r h K A E T x : ℝ}
    (hw : 0 < w) (hw' : w < 1) (hr : 0 < r) (hr' : r < 1) (hh : 0 < h)
    (hx : 0 ≤ x) (hT : h/(1-r) ≤ T) (hK : K ≤ (1-w^2)/2)
    (hlog : 1-w+h/2 ≤ -Real.log r)
    (hA : A ≤ 2*(1+x)+w*(1-w)) (hE : E ≤ 1-2*w)
    (hAE : A+E ≤ 3+2*x) :
    0 < 2*(1-w^2)*(1-r)/h + (w+x)*(1+2*x) - r*K
       + r*((1+r)*T^2 - A*T - E*h/(1-r)) := by
  obtain ⟨hb,hres,hsmall⟩ := reserve hw hw' hr hh hK hlog
  have hdiv := div_pos hh (sub_pos.mpr hr')
  have ht := hdiv.trans_le hT
  rw [mul_div_assoc E h (1-r), sub_sub]
  by_cases hs : w ≤ 1/2
  · have hc : A*T+E*(h/(1-r)) ≤ (3+2*x)*T := by
      rcases le_total 0 E with h₀ | h₀
      · nlinarith only [mul_le_mul_of_nonneg_left hT h₀, mul_le_mul_of_nonneg_right hAE ht.le]
      · have ha : A ≤ 3+2*x := by nlinarith [sq_nonneg (w-1/2)]
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg h₀ hdiv.le,
          mul_le_mul_of_nonneg_right ha ht.le]
    linarith only [sq_minorant hr hc, small_w hw hs hr hx hb, hsmall hs]
  · have hc : A*T+E*(h/(1-r)) ≤ (9/4*(1+x))*T := by
      have ha : A ≤ 9/4*(1+x) := by nlinarith [sq_nonneg (w-1/2)]
      have he : E ≤ 0 := by linarith
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg he hdiv.le,
        mul_le_mul_of_nonneg_right ha ht.le]
    linarith only [sq_minorant hr hc, large_w (le_of_not_ge hs) hw' hr hx hb, hres]

private lemma left_log {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    w + w^2/2 ≤ -Real.log (1-w) := by
  have h : 0 < 1-w := sub_pos.mpr hw'
  have h₂ := Real.le_log_one_add_of_nonneg (div_nonneg hw.le h.le)
  rw [show 1+w/(1-w) = (1-w)⁻¹ by field_simp; ring, Real.log_inv] at h₂
  apply le_trans _ h₂
  rw [le_div_iff₀ (by positivity)]
  field_simp
  nlinarith [pow_pos hw 3]

private lemma right_log {z : ℝ} (hz : 0 < z) :
    Real.log (1+z) ≤ z-z^2/(2*(1+z)) := by
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg
    (show 1 ≤ 1+z by linarith))
  rw [Real.sinh_log (by positivity)] at h
  exact h.trans_eq (by field_simp; ring)

private lemma log_bound {w z n b : ℝ} (hw : 0 < w) (hw' : w < 1) (hz : 0 < z)
    (hb : 0 < b) (hn : 1-w+b*z < n*w) :
    1-w + b*z*(w+z)/(1+z)/2 ≤ -(n*Real.log (1-w) + b*Real.log (1+z)) := by
  have h₁ := mul_le_mul_of_nonneg_left (left_log hw hw')
    (show 0 ≤ n by nlinarith)
  have h₂ := mul_le_mul_of_nonneg_left (right_log hz) hb.le
  have h₃ : b*z*(w+z)/(1+z)/2 ≤ n*w^2/2 + b*(z^2/(2*(1+z))) := by
    field_simp
    have h₄ : b*z < n*w := by linarith
    nlinarith only [mul_lt_mul_of_pos_right h₄ hw,
      mul_pos (show 0 < n by nlinarith) (show 0 < w^2*z by positivity)]
  linarith

/-- All terms in the rescaled identity, with no separate sign or
logarithmic estimates assumed. Here z = w D/(1-D). The last hypothesis
is exactly w(n-B)>1-w, the interval used in the manuscript. -/
theorem score_sign {w z n b : ℝ} (hw : 0 < w) (hw' : w < 1) (hz : 0 < z)
    (hb : 0 < b) (hn : 1-w+b*z < n*w) :
    let r := Real.exp (n*Real.log (1-w) + b*Real.log (1+z))
    let y := (1-w)*z/(1+z)
    let h := b*z*(w+z)/(1+z)
    let x := w*z
    let K := (1-w)*(w+2*y)/(1+z)
    let T := ((1+w)*(n*w-b*z)+h)/(1-r)
    let A := 2*(1+x-y)+w*(1-w)
    let E := (1-w)/(1+z)-w-w*x
    0 < 2*(1-w^2)*(1-r)/h + (w+x)*(1+2*x) - r*K
       + r*((1+r)*T^2 - A*T - E*h/(1-r)) := by
  intro r y h x K T A E
  have h₀ : 0 < 1-w := sub_pos.mpr hw'
  have hr : 0 < r := Real.exp_pos _
  have hh : 0 < h := by unfold h; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hl : 1-w+h/2 ≤ -Real.log r := by
    unfold r
    rw [Real.log_exp]
    exact log_bound hw hw' hz hb hn
  have hr' := (Real.log_neg_iff hr).mp (by linarith)
  have he : E ≤ 1-2*w := by
    have hx' : (1-w)/(1+z) ≤ 1-w := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    unfold E
    nlinarith
  apply scaled_positive hw hw' hr hr' hh hx _ _ hl _ he
  · unfold A
    nlinarith
  · unfold T
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr'.le)
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (by linarith))
  · unfold K y
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (1-w)) (sq_nonneg (1-z)),
      mul_nonneg (show 0 ≤ w*(1-w) by positivity)
        (show 0 ≤ z*(1+z) by positivity)]
  · unfold A
    linarith

#print axioms score_sign
end SplitSign

end
