module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Region

/-! Only the laws on one fixed upper tree vary after projection.
The angular region may change. The cost, exponent and erased set
are preserved through all the remaining unpriced rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace Window

variable {R : Experiment.Layout m} {j n : ℕ}
    {v v' : Experiment.Rows R B} {h : Experiment.Extends L R n}
    {a : Finset ↥L.nodes}

def shortRows (L : Experiment.Layout m) (Λ : Finset Site) (j k : ℕ)
    (v : Experiment.Rows ((region L Λ).grow (k+1)) B) (H : Word B m → Law B) :
    Experiment.Rows (region (L.grow (j+1)) Λ) B :=
  restrict v _ ((region L Λ).region_eq _).symm H (k-j-1)

abbrev bridge (L : Experiment.Layout m) (Λ : Finset Site) {j k : ℕ} (hk : j < k) :=
  covers (n := k-j-1) (j := j) (k := k) L Λ (by omega)

theorem fixed (L : Experiment.Layout m) (Λ : Finset Site) (hl : L.Separate)
    (hk : j < k) {S : Finset ((region L Λ).grow (k+1)).Index}
    (hs : ∀ x ∈ S, k+1 ≤ ((region L Λ).grow (k+1)).level x + j)
    (hz : Z ⊆ L.leaf)
    {v : Experiment.Rows ((region L Λ).grow (k+1)) B} (hu : Unpriced ρ v k)
    (hd : let r := shortRows L Λ j k v ρ.kernel;
      estimate hν t r (restore r ∅ ρ.kernel) p j D (chosen (bridge L Λ hk) S) δ χ) :
    estimate hν t v (restore v ∅ ρ.kernel) p k D S δ χ := by
  have hm : Projects ρ (bridge L Λ hk) (shortRows L Λ j k v ρ.kernel) v :=
    project _ _ hu (by omega)
  have hz' : ∀ z ∈ Z, (j+1,z) ∈ (region (L.grow (j+1)) Λ).nodes :=
    fun z h => (L.priced j z).mpr (hz h)
  have ht := shift (separate _ _ (L.grow_separate hl _))
    ((region L Λ).grow_separate (separate L Λ hl) _) hm
    (hm.restored hu (by omega)) (named L Λ (j := j) (k := k) (n := k-j-1) (by omega) hs) hz' hd
  rwa [show k-j-1+1+j = k by omega] at ht

end Window

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
