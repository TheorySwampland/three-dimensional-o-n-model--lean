module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Correction

/-! Vacuum subtraction never reads a coordinate outside the
cluster on which the correction is registered. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Finset Translation.Vacuum
open scoped Classical

variable {I : Type} {G : Gas I} {S : Finset I}
    {a b : I → ℂ} {rank : I → ℕ}

private theorem partition_eq (G : Gas I) (h : ∀ i ∈ S, a i = b i) :
    G.partition a S = G.partition b S := by
  refine sum_congr rfl fun t ht => prod_congr rfl ?_
  exact fun i hi => h i ((G.mem_families.mp ht).1 hi)

private theorem value_eq (G : Gas I) (rank : I → ℕ) (h : ∀ i ∈ S, a i = b i) :
    Logarithm.value G rank a S = Logarithm.value G rank b S := by
  refine sum_congr rfl fun i hi => congrArg Complex.log ?_
  have hs : Logarithm.before rank S i ⊆ S := filter_subset _ _
  exact congrArg₂ (· / ·)
    (partition_eq G (fun j hj => h j ((insert_subset hi hs) hj)))
    (partition_eq G (fun j hj => h j (hs hj)))

theorem correction_eq (G : Gas I) (rank : I → ℕ) (h : ∀ i ∈ S, a i = b i) :
    correction G rank a S = correction G rank b S := by
  have he : Gas.difference (Logarithm.value G rank a) S =
      Gas.difference (Logarithm.value G rank b) S := by
    refine sum_congr rfl fun s hs => congrArg (fun z : ℂ => (-1 : ℂ)^(S.card - s.card) * z) ?_
    exact value_eq G rank (fun j hj => h j (mem_powerset.mp hs hj))
  rw [correction,correction,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
