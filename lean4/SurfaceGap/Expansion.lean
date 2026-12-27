module
public import SurfaceGap.Endpoint
public import Mathlib.Data.Finset.NAry
open Filter Real Set Topology
@[expose] public section
namespace SurfaceGap
noncomputable section
open scoped Classical

/-- Minimum number of closed real balls of radius s for a finite set. -/
def cover (s : ℝ) (A : Finset ℝ) : ℝ :=
  ((sInf {k : ℕ | ∃ C : Finset ℝ, C.card = k ∧ ∀ a ∈ A, ∃ c ∈ C, |a-c| ≤ s} : ℕ) : ℝ)

theorem coverSelf (A : Finset ℝ) {s : ℝ} (hs : 0 ≤ s) : cover s A ≤ A.card := by
  unfold cover
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨A,rfl,fun a ha => ⟨a,ha,by simpa⟩⟩)

def sumCost (s : ℝ) (A : Finset ℝ) (z : ℝ) : ℝ :=
  cover s (Finset.image₂ (· + ·) A A) +
  cover s (Finset.image₂ (fun x y => x + z*y) A A)

end
end SurfaceGap
