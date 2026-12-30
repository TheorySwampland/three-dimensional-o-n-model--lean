module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Phase.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Schedule

/-! The order on any finite observation is obtained by a uniform
translation through a finite residue group. Restricting a larger
observation gives the very same law of earlier sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase

open Finset
open scoped Classical

def average (p : ℕ) (V : Finset Site) (v : Site) : (Finset Site → ℝ) →ₗ[ℝ] ℝ where
  toFun f := mean (period p (depth V)) (fun z => f (before p V v z))
  map_add' f g := mean_add _ (fun z => f (before p V v z)) (fun z => g (before p V v z))
  map_smul' a f := mean_mul _ a (fun z => f (before p V v z))

theorem average_eq (p : ℕ) (V : Finset Site) (v : Site) (f : Finset Site → ℝ) :
    average p V v f = mean (period p (depth V)) (fun z => f (before p V v z)) := rfl

theorem average_restrict (p : ℕ) {W V : Finset Site} {v : Site}
    (hv : v ∈ W) (hw : W ⊆ V) (f : Finset Site → ℝ) :
    average p V v (fun S => f (S ∩ W)) = average p W v f := by
  have h := reads p (hw hv) (fun S => f (S ∩ W))
  simp only [average_eq,before_inter p hw] at h ⊢
  exact agree h (reads p hv f)

theorem average_translate (p : ℕ) {V : Finset Site} {v : Site}
    (hv : v ∈ V) (z : Site) (f : Finset Site → ℝ) :
    average p (V.map (Equiv.addLeft z).toEmbedding) (z+v) f =
      average p V v (fun S => f (S.map (Equiv.addLeft z).toEmbedding)) := by
  have hz : z+v ∈ V.map (Equiv.addLeft z).toEmbedding := mem_map.mpr ⟨v,hv,rfl⟩
  let F := fun w => f ((before p V v w).map (Equiv.addLeft z).toEmbedding)
  have hF : Reads (period p (depth V)) F :=
    reads p hv (fun S => f (S.map (Equiv.addLeft z).toEmbedding))
  have h := reads p hz f
  simp only [average_eq,before_add] at h ⊢
  refine (agree h ?_).trans (mean_shift hF z)
  intro x y he
  exact hF _ _ (by rw [residue_add,residue_add,he])

def schedule (p : ℕ) : Schedule where
  mean := average p
  unit := fun _ => mean_const _ 1
  positive := by
    intro V v f _ h
    refine mean_nonneg _ (f := fun z => f (before p V v z)) (fun z => h _ ?_ ?_)
    · exact filter_subset _ _
    · exact fun hv => lt_irrefl (address p (z+v)) (mem_filter.mp hv).2
  restrict := fun hv hw => average_restrict p hv hw
  translate := fun hv => average_translate p hv
  telescope := by
    intro V H
    simp only [average_eq]
    rw [mean_sum,show (fun z => ∑ v ∈ V, (H (before p V v z) - H (insert v (before p V v z)))) =
      (fun _ => H ∅ - H V) from funext (fun z => telescope p V z H),mean_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase
end
