module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Match a profile by a constant and a first harmonic at the two
points separating the changes. Truncating the residual by d makes
it vanish in an open band, at uniform cost d. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average

open Filter MeasureTheory Set
open scoped Topology

variable {a b c d s t h B C K L ε α β : ℝ} {η F G U V P : ℝ → ℝ}

variable {ρ : ℝ → C(Circle, ℝ) → ℝ} {f g u v : C(Circle, ℝ)}

open scoped ComplexConjugate

private theorem pair_only {p q z w : Circle} (hp : dist p z = t) (hq : dist q z = t)
    (hn : p ≠ q) (hw : dist w z = t) : w = p ∨ w = q := by
  let m (x : Circle) := (x:ℂ) * conj (z:ℂ)
  have hm : Function.Injective m := by
    intro a b h
    exact Subtype.ext (mul_right_cancel₀ (by simp :
      conj (z:ℂ) ≠ 0) h)
  have hr {x : Circle} (hx : dist x z = t) : (m x).re = 1 - t^2/2 := by
    have he : dist x z ^ 2 = Complex.normSq ((x:ℂ)-z) := by
      rw [← Complex.sq_norm,← Complex.dist_eq]
      rfl
    rw [hx,Complex.normSq_sub,Circle.normSq_coe,Circle.normSq_coe] at he
    unfold m
    linarith only [he]
  have hi {x : Circle} (hx : dist x z = t) :
      (m x).im ^ 2 = 1 - (1-t^2/2)^2 := by
    have he : Complex.normSq (m x) = 1 := by
      unfold m
      rw [map_mul,Complex.normSq_conj,Circle.normSq_coe,Circle.normSq_coe,mul_one]
    rw [Complex.normSq_apply,hr hx] at he
    linarith only [he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hi hw).trans (hi hp).symm) with h|h
  · exact Or.inl (hm (Complex.ext ((hr hw).trans (hr hp).symm) h))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hi hw).trans (hi hq).symm) with h'|h'
  · exact Or.inr (hm (Complex.ext ((hr hw).trans (hr hq).symm) h'))
  exact (hn (hm (Complex.ext ((hr hp).trans (hr hq).symm) (neg_injective (h.symm.trans h'))))).elim

theorem match_profile (u : C(Circle, ℝ)) (z : Circle) (t : ℝ) :
    ∃ (c : ℝ) (v : ℂ), ∀ w : Circle, dist w z = t →
      (u - ContinuousMap.const Circle c - tilt v) w = 0 := by
  by_cases h : ∃ p q : Circle, dist p z = t ∧ dist q z = t ∧ p ≠ q
  · obtain ⟨p,q,hp,hq,hn⟩ := h
    let v := ((u p-u q:ℝ):ℂ)/((p:ℂ)-q)
    have he : (v*(p:ℂ)).re - (v*(q:ℂ)).re = u p - u q := by
      rw [← Complex.sub_re,← mul_sub,show v*((p:ℂ)-q) = ((u p-u q:ℝ):ℂ) from
        div_mul_cancel₀ _ (sub_ne_zero.mpr fun h => hn (Subtype.ext h)),Complex.ofReal_re]
    refine ⟨u p - (v*(p:ℂ)).re,v,fun w hw => ?_⟩
    change u w - (u p - (v*(p:ℂ)).re) - (v*(w:ℂ)).re = 0
    rcases pair_only hp hq hn hw with rfl|rfl <;> linarith only [he]
  by_cases h' : ∃ p : Circle, dist p z = t
  · obtain ⟨p,hp⟩ := h'
    refine ⟨u p,0,fun w hw => ?_⟩
    have he : w = p := Classical.byContradiction fun hn => h ⟨w,p,hw,hp,hn⟩
    change u w - u p - ((0:ℂ)*(w:ℂ)).re = 0
    simp [he]
  exact ⟨0,0,fun w hw => (h' ⟨w,hw⟩).elim⟩

theorem cut_profile {r s : ℝ} {z : Circle} (hr : r < t) (hs : t < s)
    (h : ∀ w : Circle, dist w z = t → u w = 0) (hd : 0 < d) :
    ∃ v : C(Circle, ℝ), (∀ w, |u w - v w| ≤ d) ∧
      ∃ a b : ℝ, r ≤ a ∧ a < b ∧ b ≤ s ∧ ∀ w, a < dist w z → dist w z < b → v w = 0 := by
  let v : C(Circle, ℝ) :=
    ⟨fun w => max (u w - d) 0 + min (u w + d) 0,by fun_prop⟩
  let A := {w : Circle | d ≤ |u w|}
  have hc : IsCompact A := (isClosed_le continuous_const u.continuous.abs).isCompact
  have hB := (hc.image (continuous_id.dist (continuous_const (y := z)))).isClosed
  have hn : t ∉ (fun w => dist w z) '' A := by
    rintro ⟨w,hw,he⟩
    exact hd.not_ge (by simpa [A,h w he] using hw)
  obtain ⟨δ,hδ,hh⟩ := Metric.isOpen_iff.mp hB.isOpen_compl _ hn
  refine ⟨v,fun w => ?_,max r (t-δ),min s (t+δ),le_max_left ..,
    (max_lt hr (sub_lt_self t hδ)).trans (lt_min hs (lt_add_of_pos_right t hδ)),
    min_le_left ..,fun w ha hb => ?_⟩
  · change |u w - (max (u w - d) 0 + min (u w + d) 0)| ≤ d
    rw [abs_le,max_def,min_def]
    split_ifs <;> constructor <;> linarith
  have he : |u w| < d := by
    by_contra! hw
    refine hh (show dist w z ∈ Metric.ball t δ from ?_) ⟨w,hw,rfl⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [(max_lt_iff.mp ha).2],by linarith only [(lt_min_iff.mp hb).2]⟩
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  change max (u w - d) 0 + min (u w + d) 0 = 0
  rw [max_eq_right (by linarith),min_eq_right (by linarith),add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average
