module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

open Set Filter Topology
@[expose] public section
namespace SurfaceGap

/-- The conclusion of the local expansion step on the intervals (30),(37). -/
def Saturates (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ a l : ℝ, 0 < l → 2*l < a → a + 5*l < 1 →
    (∀ t ∈ Icc 0 l, c*t ≤ f (a+t) - f a) → f (a+l) - f a = l

/-- Start at a minimum of the tilted path and continue to the last possible
endpoint. Taking c at most 1/2 allows a doubled step across that endpoint. -/
theorem continueNearZero {ε : ℝ} (he : 0 < ε) {f : ℝ → ℝ} {c p : ℝ}
    (fc : Continuous f) (mono : MonotoneOn f (Icc 0 1))
    (upper : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → f y - f x ≤ y - x)
    (hp : Tendsto (fun t => (f t - f 0) / t) (𝓝[>] 0) (𝓝 p))
    (cp : c < p) (ch : c ≤ 1/2) (sat : Saturates f c) :
    ∃ a ∈ Ioo (0 : ℝ) 1, a < ε ∧ ∀ y ∈ Icc a 1, f y - f a = y - a := by
  obtain ⟨d,hd,hd'⟩ := ((hp.eventually (lt_mem_nhds cp)).and
    ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min (by norm_num : (0:ℝ) < 1) he))))).exists
  change 0 < d ∧ d < min 1 ε at hd'
  have tilted := (lt_div_iff₀ hd'.1).mp hd
  let F := fun x => f x - c*x
  have hF : Continuous F := fc.sub (continuous_const.mul continuous_id)
  have h0 : F 0 < F d := by unfold F; linarith
  obtain ⟨u,hu,hud⟩ := ((hF.continuousWithinAt.tendsto.eventually (gt_mem_nhds h0) :
    ∀ᶠ x in 𝓝[>] 0, F x < F d).and
      ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd'.1)))).exists
  change 0 < u ∧ u < d at hud
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hud.2.le)
    hF.continuousOn
  have ad : a < d := lt_of_le_of_ne ha.2 (by
    intro e
    have := hmin (left_mem_Icc.mpr hud.2.le)
    rw [e] at this
    exact (not_le.mpr hu) this)
  have ap := hud.1.trans_le ha.1
  have a1 := ad.trans (lt_min_iff.mp hd'.2).1
  let l := min (min (a/4) ((1-a)/6)) (d-a)
  have lp : 0 < l := by unfold l; simp only [lt_min_iff]; constructor <;> [constructor;skip] <;> linarith
  have l1 : l ≤ a/4 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : l ≤ (1-a)/6 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : l ≤ d-a := min_le_right _ _
  have first := sat a l lp (by linarith) (by linarith) (by
    intro t ht
    have h := hmin (show a+t ∈ Icc u d from ⟨by linarith [ha.1,ht.1],by linarith [ht.2]⟩)
    change f a - c*a ≤ f (a+t) - c*(a+t) at h
    linarith)
  let S := Icc a 1 ∩ {x | f x - f a = x - a}
  have compact : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (fc.sub continuous_const) (continuous_id.sub continuous_const))
  have start : a+l ∈ S := ⟨⟨by linarith,by linarith⟩,by simpa using first⟩
  obtain ⟨b,hb,hmax⟩ := compact.exists_isMaxOn ⟨_,start⟩ continuous_id.continuousOn
  have ab : a < b := lt_of_lt_of_le (by linarith : a < a+l) (hmax start)
  have b1 := hb.1.2
  have be : f b - f a = b - a := hb.2
  have linear : ∀ y ∈ Icc a b, f y - f a = y - a := by
    intro y hy
    linarith [upper a y ap.le hy.1 (hy.2.trans b1), upper y b (ap.le.trans hy.1) hy.2 b1]
  suffices b = 1 by subst b; exact ⟨a,⟨ap,a1⟩,ad.trans (lt_min_iff.mp hd'.2).2,linear⟩
  by_contra h
  have bl := lt_of_le_of_ne b1 h
  let v := min ((b-a)/6) ((1-b)/10)
  have vp : 0 < v := lt_min (by linarith) (by linarith)
  have v1 : v ≤ (b-a)/6 := min_le_left _ _
  have v2 : v ≤ (1-b)/10 := min_le_right _ _
  have left := linear (b-v) ⟨by linarith,by linarith⟩
  have step := sat (b-v) (2*v) (by linarith) (by linarith) (by linarith) (by
    intro t ht
    have ct := mul_le_mul_of_nonneg_right ch ht.1
    rcases le_total t v with htv|htv
    · linarith [linear (b-v+t) ⟨by linarith [ht.1],by linarith⟩,ht.1]
    · have m := mono (show b ∈ Icc 0 1 from ⟨by linarith,b1⟩)
        (show b-v+t ∈ Icc 0 1 from ⟨by linarith,by linarith [ht.2]⟩) (by linarith)
      linarith [ht.2])
  have next : b-v+2*v ∈ S := ⟨⟨by linarith,by linarith⟩,by change f _ - _ = _; linarith⟩
  have stop : b-v+2*v ≤ b := hmax next
  linarith

theorem continueToOne {f : ℝ → ℝ} {c p : ℝ}
    (fc : Continuous f) (mono : MonotoneOn f (Icc 0 1))
    (upper : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → f y - f x ≤ y - x)
    (hp : Tendsto (fun t => (f t - f 0) / t) (𝓝[>] 0) (𝓝 p))
    (cp : c < p) (ch : c ≤ 1/2) (sat : Saturates f c) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc a 1, f y - f a = y - a := by
  obtain ⟨a,ha,_,linear⟩ := continueNearZero (by norm_num : (0:ℝ) < 1) fc mono upper hp cp ch sat
  exact ⟨a,ha,linear⟩

end SurfaceGap
