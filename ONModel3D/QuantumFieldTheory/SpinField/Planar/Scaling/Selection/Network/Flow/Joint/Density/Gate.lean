module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Switch

/-! The part of an opening which either leaves the density
unchanged or removes the first mark. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Flow.Room (Opening tag)
open Flow.Frame (Place)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {r : ℕ}
    {E₀ : F.Quantity o (Place r)} (K : F.Quantity o (Fin F.ends.count × Fin F.ends.count))
    (hk : K.weight = Weight.one) (W : Family → ℝ)
    {a : Family × Sphere} (j : Fin r) (n : ℕ)

theorem unblocked (he : E₀.weight = F.placed r) (h : 1 ≤ F.bound) (ha : tag a ∉ F.blocked) :
    (F.opened E₀ K hk (n+1)).form W (a.1,a.2,j) = E₀.form W (a.1,a.2,j) := by
  let E := F.opened E₀ K hk n
  let b : Place r := (a.1,a.2,j)
  have hb : b ∉ F.blocked := ha
  change (∑ k, (F.openTerm E₀ E K hk k).form W b) = _
  rw [Fintype.sum_option]
  have h₁ : (F.openTerm E₀ E K hk none).form W b = E₀.form W b := by
    rw [Frame.openTerm]
    apply preserve W he h
    exact Set.indicator_of_mem (Set.mem_compl hb) _
  rw [h₁,Finset.sum_eq_zero,add_zero]
  rintro (_ | ⟨q,k⟩) _
  · rw [Frame.openTerm]
    exact disabled W (Set.indicator_of_notMem hb _)
  rw [Frame.openTerm]
  apply disabled
  apply Set.indicator_of_notMem
  exact fun h₀ => hb h₀.1

variable {P : Family × Sphere → Prop}

theorem dropped (he : E₀.weight = F.placed r) (ha : tag a ∈ F.blocked)
    (hp : Opening F F.bound P a) :
    (F.openTerm E₀ (F.opened E₀ K hk n) K hk (some none)).form W (a.1,a.2,j) =
      (F.opened E₀ K hk n).form W ((F.dropped (tag a)).1,a.2,j) := by
  have hb : (a.1,a.2,j) ∈ F.blocked := ha
  rw [Frame.openTerm,paid]
  · rw [Set.indicator_of_mem hb,Pi.one_apply,one_mul]
    rfl
  change Weight.Pays (((F.opened E₀ K hk n).weight).pull F.dropped F.measurable_dropped)
    (F.placed r) (F.blocked.indicator 1) F.bound (a.1,a.2,j)
  rw [opened_weight he,Weight.Pays,Set.indicator_of_mem hb,Pi.one_apply]
  exact hp.dropPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
