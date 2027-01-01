module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.InvariantChart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Action

/-! The physical chart at the ancestor of each fine address transforms the law of every sensor in its tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Recovery.Smooth.Exterior
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement (ancestor Uses sensor tests Index Decoder At)
open Selection.Letter.Packet.Field (rebase)
open Spherical.Atlas (Resolution origin number)
open scoped Classical Topology

namespace Exchange

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {m L n k N i : ℕ} {Δ : ℝ}
    {T : Tilt (Word A m)} {J : Finset Index} {P : Decoder Index A} {Y : Reader (Word A m)}
    {s : Resolution} {d : Spacing} {c : Spacing}
    {β : Group3 →* Equiv.Perm A} {V : Reader A} {g : Group3}
    (v : Translation.Placement.Outer (normalizedLaw Q) Y n N T.zone)
    (u : Pixels.Placed m k L i (fun z hz hu => (v z hz hu).image) J)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : Uses P J)
local notation "p₀" => (Pixels.Placed.patch u hS hp (axialUnit hν) Δ)


theorem spot_law (x z : Site) (hx : ancestor m (k+2) x = z)
    (hz : z ∈ T.zone) (hu : z ∉ box N) (hi ui) :
    (p₀).law x hi ui = sensor Δ m (k+2) P (v z hz hu).image S (axialUnit hν)
      (Pixels.coarse m L i k) x := by
  subst z
  rfl

theorem transported {I : Site → Fin (s.count n)} (e : Equiv.Perm ↥(T.zone \ box N))
    (ht : ∀ z hz hu, At s n (I z) d origin Δ (v z hz hu))
    (he : ∀ z, number (s.width n) (I (e z).val) =
      Spherical.Atlas.Cell.turn g.1 (number _ (I z.val)))
    (hu : ∀ ω, P.law (values tests ω) = (rebase Q c V).law ω)
    (hβ : Selection.Letter.Packet.Field.Symmetry.Covariant β V) :
    Outer p₀ β g e := by
  intro z b r l y σ x w hi ui hj uj
  obtain ⟨hz,hz'⟩ := Finset.mem_sdiff.mp z.property
  obtain ⟨hw,hw'⟩ := Finset.mem_sdiff.mp (e z).property
  rw [spot_law v u hν hS hp x _ (spot_root z.val b r l) hz hz',
    spot_law v u hν hS hp w _ (spot_root (e z).val (digit g.1 m b)
      (digit g.1 m ∘ r) (digit g.1 m l)) hw hw']
  exact At.action g (ht _ hw hw') (ht _ hz hz') (he z) hp hu hβ hS m k (axialUnit hν)
    (Pixels.coarse m L i k) (e z).val z.val b r l y σ

end Exchange
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
