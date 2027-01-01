module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Registered

/-! Establish the whole finite action from covariance on the central tiles
and the comparison of the charted sensors at exterior addresses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Carrier.Spin (turn Covariant carryWord)
open Recovery.Letter.Restart.Symmetry (digit site)
open Recovery.Layer.Band.Tree (child)
open Reading (tip)

namespace Exchange

variable {Z : Finset Site} {g : Group3}

open Translation.Placement (ancestor ancestor_child)
open Carrier.Spin (child_site site_inverse')
open Recovery.Letter.Restart.Symmetry (Space)

open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {R ℓ : ℕ} {τ δ D : ℝ} {T : Tilt (Word A m)}
    (q : Pixels.Patch A (ancestor m (k+2)) T.zone N ℓ)
    (P : Sensor A 0 ℓ) (σ₀ : SpinConfiguration 2) (h : T.Disk δ D) (ht : |τ| < δ)
    (e : Equiv.Perm ↥(T.zone \ box N))

local notation "a₀" => (Pixels.trial (Pixels.Patch.graft q P σ₀) σ₀ h ht N R k)

def Outer (q : Pixels.Patch A (ancestor m (k+2)) T.zone N ℓ)
    (β : Group3 →* Equiv.Perm A) (g : Group3) (e : Equiv.Perm ↥(T.zone \ box N)) :=
  ∀ (z : ↥(T.zone \ box N)) d (r : Fin k → ↥(box m)) v y σ,
    let i := spot z.val d r v
    let j := spot (e z).val (digit g.1 m d) (digit g.1 m ∘ r) (digit g.1 m v)
    ∀ hi ui hj uj, (q.law i hi ui (turn g⁻¹ σ)).mass ((β g).symm y) =
      (q.law j hj uj σ).mass y

omit [MeasurableSingletonClass A] in
theorem paired (H : Word A m → Law A)
    (hp : Covariant β (Carrier.reader P)) (he : Outer q β g e)
    (z : ↥(T.zone ∪ box N)) (d : ↥(box m)) (r : Fin k → ↥(box m)) (v : ↥(box m))
    (y : A) (σ : SpinConfiguration 2) :
    ((a₀).lowest H (turn g⁻¹ σ) (spot z.val d r v)).mass ((β g).symm y) =
      ((a₀).lowest H σ (spot (reindex g e z).val (digit g.1 m d)
        (digit g.1 m ∘ r) (digit g.1 m v))).mass y := by
  revert z
  apply Exchange.cases
  · intro z
    rw [move_inner,q.original P σ₀ h ht H _ (by rw [spot_root]; exact z.property),
      q.original P σ₀ h ht H _ (by rw [spot_root]; exact (digit g.1 N z).property)]
    change _ = (P.read σ (spot (site g.1 z.val) _ _ _)).mass _
    rw [spot_site]
    exact rotated hp g _ _ _
  intro z
  have hz := mem_sdiff.mp z.property
  have hw := mem_sdiff.mp (e z).property
  rw [move_outer,q.remote P σ₀ h ht H _ (by rw [spot_root]; exact hz.1)
      (by rw [spot_root]; exact hz.2),
    q.remote P σ₀ h ht H _ (by rw [spot_root]; exact hw.1)
      (by rw [spot_root]; exact hw.2)]
  exact he z d r v y σ _ _ _ _

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
