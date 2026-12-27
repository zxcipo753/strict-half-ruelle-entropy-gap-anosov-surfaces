module
public import SurfaceGap.Jacobi
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
open Set
open scoped InnerProductSpace ComplexConjugate
@[expose] public section
namespace SurfaceGap
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem spectralMass {v : I → E} (hv : Orthonormal ℂ v) (s : Finset I) (c : I → ℂ) :
    ‖∑ i ∈ s, c i • v i‖^2 = ∑ i ∈ s, ‖c i‖^2 := by
  have h := hv.inner_sum c c s
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' _

theorem residualVariance {v : I → E} (hv : Orthonormal ℂ v) (s : Finset I)
    (P : E →ₗ[ℂ] E) (ev : I → ℝ) (c : I → ℂ)
    (eig : ∀ i ∈ s, P (v i) = (ev i : ℂ) • v i) (energy : ℝ) :
    let u := ∑ i ∈ s, c i • v i
    ‖P u - (energy : ℂ) • u‖^2 = ∑ i ∈ s, ‖c i‖^2 * (ev i-energy)^2 := by
  dsimp only
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have e : ∀ i ∈ s, P (c i • v i) - (energy : ℂ) • c i • v i =
      (c i * ((ev i-energy : ℝ) : ℂ)) • v i := by
    intro i hi
    rw [map_smul,eig i hi,smul_smul,smul_smul,← sub_smul,Complex.ofReal_sub,
      mul_sub,mul_comm (energy : ℂ)]
  rw [Finset.sum_congr rfl e,spectralMass hv]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem spectralWindow {v : I → E} (hv : Orthonormal ℂ v) (s : Finset I)
    (P : E →ₗ[ℂ] E) (ev : I → ℝ) (c : I → ℂ)
    (eig : ∀ i ∈ s, P (v i) = (ev i : ℂ) • v i)
    (unit : ‖∑ i ∈ s, c i • v i‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (window : ∀ i ∈ s, |ev i-1| ≤ r) :
    let u := ∑ i ∈ s, c i • v i
    ‖P u - u‖ ≤ r := by
  have bound : (∑ i ∈ s, ‖c i‖^2 * (ev i-1)^2) ≤ ∑ i ∈ s, ‖c i‖^2 * r^2 := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((window i hi).trans (le_abs_self r)))
      (sq_nonneg _)
  have e := residualVariance hv s P ev c eig 1
  simp only [Complex.ofReal_one,one_smul] at e
  rw [← Finset.sum_mul,← spectralMass hv,unit,one_pow,one_mul] at bound
  exact (sq_le_sq₀ (norm_nonneg _) hr).mp (e.trans_le bound)

/-- Equation (38) on a differentiable vector. The derivative is specified
only on this orbit. q represents Qv and need not be spectrally localized. -/
theorem orbitResidual (U : ℝ → E →ₗᵢ[ℂ] E) (v q : E) {h : ℝ} (hh : 0 < h)
    (initial : U 0 v = v)
    (evol : ∀ t : ℝ, HasDerivAt (fun r => U r v) ((-Complex.I / (h:ℂ)) • U t q) t)
    (s : ℝ) : ‖U s v - v‖ ≤ ‖q‖ / h * |s| := by
  have bound (t : ℝ) : ‖(-Complex.I / (h:ℂ)) • U t q‖ ≤ ‖q‖ / h := by
    rw [norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hh,LinearIsometry.norm_map,one_div,div_eq_mul_inv,mul_comm]
  have lip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => U r v) (f' := fun t => (-Complex.I / (h:ℂ)) • U t q)
    (fun t _ => (evol t).hasDerivWithinAt) (fun t _ => bound t)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ 0) (mem_univ s)
  simpa only [initial,sub_zero,Real.norm_eq_abs] using lip

/-- Translation of one whole bounded test, with the factor in (39). -/
theorem translatedTest (U : ℝ → E →ₗᵢ[ℂ] E) (v q : E) {h L j C : ℝ}
    (hh : 0 < h) (hl : 0 < L) (hj : 0 < j)
    (initial : U 0 v = v) (unit : ‖v‖ = 1)
    (evol : ∀ t : ℝ, HasDerivAt (fun r => U r v) ((-Complex.I / (h:ℂ)) • U t q) t)
    (res : ‖q‖ ≤ C*h/(j*L)) (s : ℝ) (hs : |s| ≤ 2*L) (B : E →L[ℂ] E) :
    ‖⟪B (U s v), U s v⟫_ℂ - ⟪B v, v⟫_ℂ‖ ≤ (4*C/j)*‖B‖ := by
  have small : ‖U s v-v‖ ≤ 2*C/j := by
    refine (orbitResidual U v q hh initial evol s).trans ?_
    calc
      _ ≤ ‖q‖ / h * (2*L) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (C*h/(j*L))/h * (2*L) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right res hh.le) (by positivity)
      _ = _ := by field_simp
  have split : ⟪B (U s v), U s v⟫_ℂ - ⟪B v, v⟫_ℂ =
      ⟪B (U s v-v), U s v⟫_ℂ + ⟪B v, U s v-v⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  rw [LinearIsometry.norm_map,unit,mul_one]
  have one := B.le_opNorm v
  rw [unit,mul_one] at one
  have e1 := B.le_opNorm (U s v-v)
  have e2 := mul_le_mul_of_nonneg_right one (norm_nonneg (U s v-v))
  have e3 := mul_le_mul_of_nonneg_left small (norm_nonneg B)
  rw [show 4*C/j*‖B‖ = 2*(‖B‖*(2*C/j)) by ring]
  linarith

end SurfaceGap
