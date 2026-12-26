module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Block
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Block
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Four

/-! A matrix estimate for a table on any set of sites. Only the indices
of nonzero entries need satisfy the geometric constraints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Table.Partition

variable {α β ι : Type} [Fintype α] [Fintype β] {A M : α → β → ℝ} {b c : ℝ}

/-- Pointwise comparison with a nonnegative matrix. -/
theorem dominated (h : Bound M c) (hb : 0 ≤ b) (hA : ∀ p q, |A p q| ≤ b * M p q) :
    Bound A (b*c) := by
  refine ⟨mul_nonneg hb h.1,fun u v => ?_⟩
  have hs {I : Type} [Fintype I] (w : I → ℝ) : size (fun i => |w i|) = size w := by
    simp [size]
  have he := (le_abs_self _).trans (h.2 (fun i => |u i|) (fun j => |v j|))
  rw [hs,hs] at he
  rw [mul_assoc b c,mul_assoc b]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left he hb))
  rw [mul_sum]
  refine sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [abs_mul,abs_mul,← mul_assoc,← mul_assoc]
  gcongr
  exact hA p q

variable [DecidableEq ι] [Fintype ι] {S : Finset Site}

/-- A table with sites restricted to a common finite set. -/
def table (s : ι → Prop) [DecidablePred s] (S : Finset Site) (F : (ι → Site) → ℝ) :=
  bend s fun x : ι → ↥S => F fun i => (x i).val

theorem table_block (s : ι → Prop) [DecidablePred s] (S : Finset Site)
    (F : (ι → Site) → ℝ) (a : {i // s i}) (l : {i // ¬s i})
    (anchor : Site → Site) (near : Site → Finset Site)
    (ha : ∀ x, F x ≠ 0 → anchor (x a) ∈ near (x l)) {m : ℕ}
    (hm : ∀ v, #(near v) ≤ m) (hc : 0 ≤ c)
    (he : ∀ g, ∀ X : Finset (ι → Site), (∀ x ∈ X, anchor (x a) = g ∧ F x ≠ 0) →
      ∑ x ∈ X, F x ^ 2 ≤ c ^ 2) : Bound (table s S F) (√m * c) := by
  classical
  let P := {i // s i} → ↥S
  let Q := {i // ¬s i} → ↥S
  let X (w : P × Q) (i : ι) : Site :=
    ((Equiv.piEquivPiSubtypeProd s (fun _ => ↥S)).symm w i).val
  have inj : Function.Injective X := by
    intro u v h
    exact (Equiv.piEquivPiSubtypeProd s (fun _ => ↥S)).symm.injective
      (funext fun i => Subtype.ext (congrFun h i))
  have hxa (w) : X w a = (w.1 a).val := by simp [X, Equiv.piEquivPiSubtypeProd, a.2]
  have hxl (w) : X w l = (w.2 l).val := by simp [X, Equiv.piEquivPiSubtypeProd, l.2]
  refine bound_iff_top.mpr ⟨by positivity, Cumulant.Count.top_block _
    (fun p => anchor (p a).val) (fun q => near (q l).val) (fun p q hp => ?_)
    (fun _ => hm _) hc (fun g => ?_)⟩
  · simpa only [hxa,hxl] using ha (X (p,q)) hp
  let B := (univ.filter fun p : P => anchor (p a).val = g) ×ˢ (univ : Finset Q)
  let E := B.filter fun w => F (X w) ≠ 0
  have h : ∑ w ∈ B, F (X w) ^ 2 ≤ c ^ 2 := by
    have hm' := he g (E.image X) fun y hy => by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      obtain ⟨hw,hf⟩ := mem_filter.mp hw
      rw [hxa]
      exact ⟨(mem_filter.mp (mem_product.mp hw).1).2,hf⟩
    rw [sum_image inj.injOn] at hm'
    exact (sum_subset (filter_subset _ _) fun w hw hw' => by
      have hz : F (X w) = 0 := by_contra fun hn => hw' (mem_filter.mpr ⟨hw,hn⟩)
      simp [hz]).symm.trans_le hm'
  rw [sum_product] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
