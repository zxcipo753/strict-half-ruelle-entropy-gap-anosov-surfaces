module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

open Real Set
@[expose] public section
namespace SurfaceGap

theorem verticalCone (j k K : ℝ) (nz : 0 < j^2 + k^2)
    (cone : (2*|K|+1)*j^2 ≤ k^2) :
    (j*(-K*j) - k*k)/(j^2+k^2) ≤ -(1/2) := by
  apply (div_le_iff₀ nz).mpr
  linarith [mul_le_mul_of_nonneg_right (neg_le_abs K) (sq_nonneg j)]

theorem riccati {j k : ℝ → ℝ} {K t : ℝ}
    (dj : HasDerivAt j (k t) t) (dk : HasDerivAt k (-K*j t) t) (nj : j t ≠ 0) :
    HasDerivAt (fun s => k s / j s) (-(k t / j t)^2-K) t := by
  have e : -(k t / j t)^2-K = ((-K*j t)*j t - k t*k t)/j t^2 := by
    field_simp
    ring
  rw [e]
  exact dk.div dj nj

theorem logGap {r s : ℝ → ℝ} {K t : ℝ}
    (dr : HasDerivAt r (-(r t)^2-K) t) (ds : HasDerivAt s (-(s t)^2-K) t)
    (gap : s t < r t) :
    HasDerivAt (fun x => log (r x - s x)) (-(r t + s t)) t := by
  have h := (dr.sub ds).log (sub_pos.mpr gap).ne'
  have eq : -(r t + s t) = (-(r t)^2-K-(-(s t)^2-K))/(r t-s t) := by
    apply (eq_div_iff (sub_pos.mpr gap).ne').mpr
    ring
  rw [eq]
  exact h

/-- Both balanced multipliers, with no sign assumption on either slope. -/
theorem balanced {r s u v : ℝ → ℝ} {K t : ℝ}
    (dr : HasDerivAt r (-(r t)^2-K) t) (ds : HasDerivAt s (-(s t)^2-K) t)
    (du : HasDerivAt u (r t*u t) t) (dv : HasDerivAt v (s t*v t) t)
    (hu : 0 < u t) (hv : 0 < v t) (gap : s t < r t) :
    HasDerivAt (fun x => log (u x) + log (r x-s x)/2) ((r t-s t)/2) t ∧
    HasDerivAt (fun x => log (v x) + log (r x-s x)/2) (-((r t-s t)/2)) t := by
  have dh := (logGap dr ds gap).div_const 2
  have a := (du.log hu.ne').add dh
  have b := (dv.log hv.ne').add dh
  rw [mul_div_cancel_right₀ _ hu.ne'] at a
  rw [mul_div_cancel_right₀ _ hv.ne'] at b
  exact ⟨by convert a using 1; ring, by convert b using 1; ring⟩

/-- Exponentiate a two-sided rate estimate on an actual ray segment. -/
theorem rayGrowth {A R : ℝ → ℝ} {a b lo hi : ℝ} (ab : a < b)
    (pos : ∀ t ∈ Icc a b, 0 < A t)
    (der : ∀ t ∈ Icc a b, HasDerivAt (fun x => log (A x)) (R t) t)
    (bounds : ∀ t ∈ Ioo a b, lo ≤ R t ∧ R t ≤ hi) :
    exp (lo*(b-a)) * A a ≤ A b ∧ A b ≤ exp (hi*(b-a)) * A a := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (fun t => log (A t)) R ab
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Ioo_subset_Icc_self ht))
  have e := (eq_div_iff (sub_pos.mpr ab).ne').mp h
  have eq : exp (R x * (b-a)) * A a = A b := by
    rw [e, exp_sub, exp_log (pos b (right_mem_Icc.mpr ab.le)),
      exp_log (pos a (left_mem_Icc.mpr ab.le)), div_mul_cancel₀ _ (pos a (left_mem_Icc.mpr ab.le)).ne']
  have mono : Monotone (fun z => exp (z*(b-a))*A a) := fun _ _ hle =>
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr ab.le))) (pos a (left_mem_Icc.mpr ab.le)).le
  exact ⟨(mono (bounds x hx).1).trans_eq eq, eq.symm.trans_le (mono (bounds x hx).2)⟩

theorem mixedCoefficient (w d dd : ℝ) (hw : 0 < w) :
    let K := -w^2 + dd/(2*w) - 3*d^2/(4*w^2)
    let z := -d/(2*w)
    let dz := -dd/(2*w) + d^2/(2*w^2)
    dz+d+(z+w)^2 = -K ∧ dz-d+(z-w)^2 = -K ∧ ((z-w)-(z+w))/w = -2 := by
  dsimp
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

end SurfaceGap
