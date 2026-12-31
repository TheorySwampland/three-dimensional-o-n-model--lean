module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Twins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Action

/-! Pass microscopic symmetry through the cut without requiring the
corrected rows above it to be equivariant at every finite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {v : Rows R B} {z : Site} {P : Sensor B 0 ℓ}

open Recovery.Letter.Restart.Symmetry (Group3 digit site)
open Carrier.Spin (turn)
open StatisticalMechanics

variable {β : Group3 →* Equiv.Perm B} {a : Group3}
    {η ξ : Pattern 2 R.region}


theorem Turn.matches (u : Turn L B) {p : Prices L B}
    (hp : ∀ z y, p.factor (u.target z) (u.move z y) = p.factor z y)
    (hH : Calibration.Equivariant β (fun w => (H w).mass))
    (hc : ∀ σ, Extends.Agrees L k H r v (read L.region σ) (read R.region σ))
    (hs : ∀ z d, ∃ g, u.color z d = (β g).symm ∧ ∀ σ,
      Twins v H β g (read R.region σ) (read R.region (turn a⁻¹ σ)) k
        (R.down k z.val d) (R.down k (u.target z).val (u.localMap z d))) :
    u.Matches a r p := by
  refine ⟨hp,?_⟩
  intro z d σ y
  obtain ⟨g,hg,hm⟩ := hs z d
  rw [← hc _ _ _,← hc _ _ _,hg]
  exact (hm σ).mass hH y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
