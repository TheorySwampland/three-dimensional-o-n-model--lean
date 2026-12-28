module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Split

/-! The two components of a cut free graph carry the two physical
finite-volume free laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open MeasureTheory hiding average
open Stress.Fixed Stress.Fixed.Shell.Joint
open Stress.Fixed.Shell.Delete (cut)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds)
open NonGaussian

variable {Ω D : Finset Site} {F : SpinConfiguration 2 → SpinConfiguration 2 → ℝ}

def law (D : Finset Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw betaChi D 0 (exterior 0)

theorem continuous_inner (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hc : Continuous F.uncurry) : Continuous (fun σ => ∫ τ, F σ τ ∂ν.toMeasure) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := F) isCompact_univ hc.continuousOn (fun _ τ _ h => (h (Set.mem_univ τ)).elim))

theorem factor (o : ↥Ω) (hD : D ⊆ Ω) (hc : Continuous F.uncurry)
    (ha : ∀ τ, DependsOn (fun σ => F σ τ) (D : Set Site))
    (hb : ∀ σ, DependsOn (F σ) ((Ω \ D : Finset Site) : Set Site)) :
    average (Tube.weight betaChi o (internalBonds Ω \ cut D)) (sample Ω fun σ => F σ σ) =
      ∫ σ, ∫ τ, F σ τ ∂(law (Ω \ D)).toMeasure ∂(law D).toMeasure := by
  let L (z : ↥Ω → Circle) := fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z)
  have he : Ω \ D ⊆ Ω := Finset.sdiff_subset
  have hw (A) : Continuous (induced betaChi o A) := continuous_graphWeight _ _ _
  have hf : Continuous fun σ => F σ σ := hc.comp (continuous_id.prodMk continuous_id)
  have hv (σ) : Continuous (F σ) := hc.comp (continuous_const.prodMk continuous_id)
  have hi : DependsOn (fun σ => ∫ τ, F σ τ ∂(law (Ω \ D)).toMeasure) (D : Set Site) := by
    intro σ ρ h
    exact integral_congr_ae (.of_forall fun τ => ha τ h)
  refine (split (G := fun z w => F (L z) (L w)) (region_disjoint Finset.sdiff_disjoint.symm)
    (hw D) (hw (Ω \ D)) (cut_factor o hD _) (induced_depends _ _ hD) (induced_depends _ _ he)
    (continuous_sample hf) (fun w => sample_depends hD (ha (L w)))
    (fun z => sample_depends he (hb (L z)))).trans ?_
  refine Eq.trans ?_ (average_induced betaChi o hD (continuous_inner _ hc) hi)
  refine congrArg (average (induced betaChi o D)) (funext fun z => ?_)
  exact average_induced betaChi o he (hv (L z)) (hb (L z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut
end
