module
public import SurfaceGap.Jacobi
open Real Set
@[expose] public section
namespace SurfaceGap

/-- Along two solutions of the same Jacobi equation the oriented area
is constant, including at zeros of a horizontal component. -/
theorem wronskian {j k u v K : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (sol : ∀ t ∈ Icc a b, HasDerivAt j (k t) t ∧ HasDerivAt k (-K t*j t) t ∧
      HasDerivAt u (v t) t ∧ HasDerivAt v (-K t*u t) t) :
    k b*u b - j b*v b = k a*u a - j a*v a := by
  rcases ab.eq_or_lt with e|h
  · rw [e]
  let W := fun t => k t*u t - j t*v t
  have d : ∀ t ∈ Icc a b, HasDerivAt W 0 t := by
    intro t ht
    obtain ⟨dj,dk,du,dv⟩ := sol t ht
    convert (dk.mul du).sub (dj.mul dv) using 1
    ring
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) h
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_pos.mpr h).ne').mp hx).symm :
    W b - W a = 0)

/-- A single strict increase of the horizontal ratio orders the slopes
on the entire segment. No sign of curvature or of either slope is used. -/
theorem jacobiOrder {j k u v K : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (sol : ∀ t ∈ Icc a b, HasDerivAt j (k t) t ∧ HasDerivAt k (-K t*j t) t ∧
      HasDerivAt u (v t) t ∧ HasDerivAt v (-K t*u t) t)
    (pos : ∀ t ∈ Icc a b, 0 < j t ∧ 0 < u t)
    (grow : j a/u a < j b/u b) :
    ∀ t ∈ Icc a b, v t/u t < k t/j t := by
  have inv (t) (ht : t ∈ Icc a b) : k t*u t - j t*v t = k a*u a - j a*v a :=
    wronskian (K := K) ht.1 fun s hs => sol s ⟨hs.1,hs.2.trans ht.2⟩
  have diff (t) (ht : t ∈ Icc a b) : HasDerivAt (fun s => j s/u s)
      ((k t*u t - j t*v t)/u t^2) t :=
    (sol t ht).1.div (sol t ht).2.2.1 (pos t ht).2.ne'
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (fun s => j s/u s)
    (fun t => (k t*u t - j t*v t)/u t^2) ab
    (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => diff t (Ioo_subset_Icc_self ht))
  have h := Ioo_subset_Icc_self hx
  have w : 0 < (k x*u x-j x*v x)/u x^2 :=
    e.symm ▸ div_pos (sub_pos.mpr grow) (sub_pos.mpr ab)
  have det := (lt_div_iff₀ (pow_pos (pos x h).2 2)).mp w
  rw [inv x h,zero_mul] at det
  intro t ht
  rw [div_lt_div_iff₀ (pos t ht).2 (pos t ht).1]
  linarith [inv t ht]

/-- Rectangle cross difference for a generating phase, expressed using
an actual interior value of its mixed derivative. -/
theorem rectanglePhase (F X J : ℝ → ℝ → ℝ) {a b c d : ℝ} (ab : a < b) (cd : c < d)
    (dx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun z => F z y) (X x y) x)
    (dy : ∀ x ∈ Ioo a b, ∀ y ∈ Icc c d, HasDerivAt (X x) (J x y) y) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo c d,
      (F b d - F b c) - (F a d - F a c) = J x y * (d-c) * (b-a) := by
  have der (x) (hx : x ∈ Icc a b) :=
    (dx x hx d (right_mem_Icc.mpr cd.le)).sub (dx x hx c (left_mem_Icc.mpr cd.le))
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope (fun z => F z d - F z c)
    (fun z => X z d - X z c) ab
    (fun z hz => (der z hz).continuousAt.continuousWithinAt)
    (fun z hz => der z (Ioo_subset_Icc_self hz))
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope (X x) (J x) cd
    (fun z hz => (dy x hx z hz).continuousAt.continuousWithinAt)
    (fun z hz => dy x hx z (Ioo_subset_Icc_self hz))
  refine ⟨x,hx,y,hy,?_⟩
  rw [(eq_div_iff (sub_pos.mpr cd).ne').mp ey,(eq_div_iff (sub_pos.mpr ab).ne').mp ex]

/-- Smooth branch of (23), in the orientation with positive mixed
derivative of log J. One of the two outer quarters avoids any level. -/
theorem smoothHole (J X K : ℝ → ℝ → ℝ) {a b c d m : ℝ} (ab : a < b) (cd : c < d)
    (hm : 0 < m)
    (dx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun z => log (J z y)) (X x y) x)
    (dy : ∀ x ∈ Ioo a b, ∀ y ∈ Icc c d, HasDerivAt (X x) (K x y) y)
    (lower : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, m ≤ K x y) (level : ℝ) :
    ∃ l : ℝ, a ≤ l ∧ l + (b-a)/4 ≤ b ∧ ∀ x ∈ Icc l (l + (b-a)/4),
      m*(d-c)*(b-a)/4 ≤ |log (J x d) - log (J x c) - level| := by
  let D := fun x => log (J x d) - log (J x c)
  let z := (a+b)/2
  have step (u v : ℝ) (au : a ≤ u) (uv : u < v) (vb : v ≤ b) :
      m*(d-c)*(v-u) ≤ D v-D u := by
    obtain ⟨x,hx,y,hy,e⟩ := rectanglePhase (fun x y => log (J x y)) X K uv cd
      (fun x h => dx x ⟨au.trans h.1,h.2.trans vb⟩)
      (fun x h => dy x ⟨au.trans_lt h.1,h.2.trans_le vb⟩)
    unfold D
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (lower x ⟨au.trans_lt hx.1,hx.2.trans_le vb⟩ y hy) (sub_nonneg.mpr cd.le))
      (sub_nonneg.mpr uv.le)
  have pos := mul_pos hm (sub_pos.mpr cd)
  have az : a < z := by unfold z; linarith
  have zb : z < b := by unfold z; linarith
  rcases le_total (D z) level with h|h
  · refine ⟨a,le_rfl,by linarith,?_⟩
    intro x hx
    apply le_trans _ (neg_le_abs (D x-level))
    have dist : (b-a)/4 ≤ z-x := by unfold z; linarith [hx.2]
    linarith [step x z hx.1 (by linarith) zb.le,mul_le_mul_of_nonneg_left dist pos.le]
  · refine ⟨b-(b-a)/4,by linarith,by linarith,?_⟩
    intro x hx
    apply le_trans _ (le_abs_self (D x-level))
    have dist : (b-a)/4 ≤ x-z := by unfold z; linarith [hx.1]
    linarith [step z x az.le (by linarith) (by linarith [hx.2]),
      mul_le_mul_of_nonneg_left dist pos.le]

end SurfaceGap
