module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Orbit

/-! The product of the two discounts is the target discount. This agrees with the analytic source on the entire signed orbit, including the common time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter Network Resolve
open scoped Topology Classical

variable {X D V E I G U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup I] [NormedSpace ℝ I]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048


variable {P : Type} [MeasurableSpace P] {γ η : ℝ}
local notation "Info" => Table.Map (ℤ × P)
local notation "Entry" => Table.Map P
local notation "Rows" => Both (D →L[ℝ] E)

variable {M : G →L[ℝ] G}

theorem split_weight (hγ : 0 < γ) (η : ℝ) (t : ℤ) :
    weight (η/γ) t * weight γ t = weight η t := by
  rw [weight_ratio,mul_assoc,inv_mul_cancel₀ (weight_pos hγ t).ne',mul_one]

theorem orbit_pair (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hi : η ∈ Set.Ioo (0:ℝ) γ)
    (hu : IsUnit M) (hf : IsUnit (Resolve.upper D γ M)) (hb : IsUnit (Resolve.lower D γ M))
    (ha : IsUnit (Resolve.upper D η M)) (hd : IsUnit (Resolve.lower D η M))
    (A : Table.Map P →L[ℝ] E →L[ℝ] V) (B : E →L[ℝ] V)
    (a : Info) (z : Table.Map P) (he : ∀ t, row P t a = weight (η/γ) t • z)
    (Y : G →L[ℝ] E) :
    (couple D A a + direct D η γ B).comp (orbit D γ M Y) =
      orbit D η M ((A z+B).comp Y) := by
  have hη : η ∈ Set.Ioc (0:ℝ) 1 := ⟨hi.1,(hi.2.trans hγ.2).le⟩
  refine ContinuousLinearMap.ext fun R =>
    both_ext (mixed hi A B a _) (roll_matched hη ..) fun t => ?_
  rw [ContinuousLinearMap.comp_apply,_root_.add_apply,map_add,couple_read,direct_read hi,
    he,map_smul,Touch.Halo.orbit_at ⟨hγ.1,hγ.2.le⟩ hu hf hb,
    Touch.Halo.orbit_at hη hu ha hd]
  simp only [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
    smul_smul,split_weight hγ.1,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc,smul_add]
  rw [mul_comm (weight γ t),split_weight hγ.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
