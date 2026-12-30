module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Redraw

/-! A finite angular report and domination on the retained
marginal give the forward comparison on the full table. The
preparation varies with the lattice index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Critical Uniqueness
open scoped Classical Topology

variable {ι : Type*} {l : Filter ι} {D L B H J K : ι → Set Site}
    {η : ι → Measure Patch.Spin} {P : ι → Pair}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q} {j : ι → ℕ} {t : ℝ}

theorem reported_direct [∀ i, IsProbabilityMeasure (η i)] (hS : IsRawField S)
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i))
    (hu : Reported h l j t L B K D η)
    (hd : Dominates l (fun i => D i ∩ H i) (fun _ => vacuum) η) :
    Dominates l D (fun i => replaced (H i) (J i)) η := by
  have hb := hd.smaller (E := B) (hr.mono fun _ hi => Set.subset_inter hi.remote hi.retain)
  have hs := hu.density hS hr hb
  refine redraw_forward hr (Dominates.of_approximation fun δ hδ => ?_) hd
  obtain ⟨C,hC,m,_,hm⟩ := hs δ hδ
  exact ⟨C,hC,m,hm⟩

theorem trial_direct (hS : IsRawField S)
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i))
    (hu : Patch.Trial h l j t L B K D P)
    (hm : ∀ᶠ i in l, 0 < ((fieldMeasure (P i)).mass : ℝ))
    (hd : Dominates l (fun i => D i ∩ H i) (fun _ => vacuum)
      (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure)) :
    Dominates l D (fun i => replaced (H i) (J i))
      (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) :=
  reported_direct hS hr (hu.reported hm) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
