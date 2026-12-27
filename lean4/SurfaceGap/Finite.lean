module
public import SurfaceGap.Endpoint
public import Mathlib.Algebra.BigOperators.Field
open Finset
@[expose] public section
namespace SurfaceGap

/-- A threshold valid simultaneously on every component. -/
theorem widthChoice (N m B b : ℝ) (hN : 1 ≤ N) (hm : 0 < m) (hB : 0 < B) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r^2 < 1 ∧ N*r^2*(m+B/2) ≤ m/2 ∧ 0 < b*r/2 ∧
      ∀ norm : ℝ, r/2 ≤ norm → (b*r/2)/norm ≤ b := by
  have hn : 0 < N := by linarith
  let r := m/(N*(2*m+B))
  have hr : 0 < r := by unfold r; positivity
  have h : r < 1 := by
    apply (div_lt_one (by positivity : 0 < N*(2*m+B))).mpr
    nlinarith
  have e := (div_mul_cancel₀ m (by positivity : N*(2*m+B) ≠ 0))
  change r*(N*(2*m+B)) = m at e
  refine ⟨r,hr,by nlinarith,?_,by positivity,?_⟩
  · have h2 : r^2 ≤ r := by nlinarith
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hn.le)
      (by positivity : 0 ≤ m+B/2)]
  · intro x hx
    exact (div_le_iff₀ (by linarith : 0 < x)).mpr (by nlinarith)

variable {I : Type*}

/-- Sum the loss over all components, charging at most one threshold per
component even when the normalized residual is uncontrolled. -/
theorem componentGain (s : Finset I) (w H D : I → ℝ) (m B ξ : ℝ)
    (hm : 0 < m) (hb : 0 < B) (hx : 0 ≤ ξ)
    (small : (s.card : ℝ)*ξ*(m+B/2) ≤ m/2)
    (prob : ∑ i ∈ s, w i = 1)
    (bounds : ∀ i ∈ s, 0 ≤ w i ∧ 0 ≤ H i ∧ D i ≤ B)
    (good : ∀ i ∈ s, ξ ≤ w i → D i/2 + m ≤ H i) :
    let h := ∑ i ∈ s, w i * H i
    let d := ∑ i ∈ s, w i * D i
    d/2 + m/2 ≤ h ∧ (1/2 + m/(2*B))*d ≤ h := by
  have total := sum_le_sum (s := s) (f := fun i => w i * D i) (g := fun i => w i * B)
    fun i hi => mul_le_mul_of_nonneg_left (bounds i hi).2.2 (bounds i hi).1
  rw [← sum_mul,prob,one_mul] at total
  have loss : ∀ i ∈ s, w i*D i/2 + w i*m - ξ*(m+B/2) ≤ w i*H i := by
    intro i hi
    obtain ⟨wi,hi',di⟩ := bounds i hi
    rcases le_total ξ (w i) with h|h
    · linarith [mul_le_mul_of_nonneg_left (good i hi h) wi,
        mul_nonneg hx (by positivity : 0 ≤ m+B/2)]
    · linarith [mul_nonneg wi hi',mul_le_mul_of_nonneg_left di wi,
        mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ m+B/2)]
  have allLoss := sum_le_sum loss
  rw [sum_sub_distrib,sum_add_distrib,← sum_div,← sum_mul,prob,sum_const,nsmul_eq_mul] at allLoss
  have ratio := mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ m/(2*B))
  have eq : m/(2*B)*B = m/2 := by field_simp
  dsimp
  constructor <;> linarith

/-- A threshold applied to signed row sums. Restricting to selected cells
preserves the contribution of every retained aligned row. -/
theorem alignment (s : Finset I) (score : I → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (threshold : 2*s.card*c ≤ ∑ i ∈ s, score i) :
    let aligned := s.filter (fun i => c ≤ score i)
    (∑ i ∈ s, score i) ≤ 2*(∑ i ∈ aligned, score i) ∧
    ∀ rows : Finset I, rows ⊆ aligned → rows.card*c ≤ ∑ i ∈ rows, score i := by
  classical
  dsimp
  constructor
  · have h := hc
    have low : ∑ i ∈ s with ¬ c ≤ score i, score i ≤
          ∑ _i ∈ s with ¬ c ≤ score _i, c :=
        sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
    rw [sum_const,nsmul_eq_mul] at low
    have hcard := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_filter_le s (fun i => ¬ c ≤ score i)) : ((s.filter (fun i => ¬ c ≤ score i)).card : ℝ) ≤ s.card) h
    linarith [sum_filter_add_sum_filter_not s (fun i => c ≤ score i) score]
  · intro rows sub
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (mem_filter.mp (sub hi)).2

theorem contactRatio (p q J K : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hJ : J ≠ 0) :
    (K/(p*q))/(J/(p*q)) = K/J := by field_simp

theorem phaseCritical (x y c d : ℝ) (h : d < c) :
    let z := (x-y)/(c-d)
    c*z+y = d*z+x ∧ (c-d)*z^2/2+(y-x)*z = -(x-y)^2/(2*(c-d)) := by
  have hn := (sub_pos.mpr h).ne'
  dsimp
  constructor <;> field_simp <;> ring

theorem shearCancel (l a s t b : ℝ) (hl : l ≠ 0) :
    l^2*(a+s) + l*(b-l*s+t/l) = l^2*a+l*b+t := by
  field_simp
  ring

theorem scales (a l : ℝ) (hl : 0 < l) (ha : 2*l < a) (he : a + 5*l < 1) :
    l < a*(3/4) ∧ 3*l < (1-(a+l))*(3/4) := by
  constructor <;> linarith

theorem partner (p q u v x y : ℝ) (hp : p ≠ 0) :
    p*((u-x)+(q/p)*(v-y)) = (p*u+q*v)-(p*x+q*y) := by
  field_simp
  ring

end SurfaceGap
