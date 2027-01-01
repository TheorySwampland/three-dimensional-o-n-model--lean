module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Prescribed

/-! Use the original survey law and the same vector table throughout an accumulating family of physical measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Period.Separated (residue residue_project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "β" => (width m:ℝ)

open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Eliminate (low Label)

namespace Survey

variable (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}
    {T ι : Type} [Fintype T] [Fintype ι] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {q L h k v₀ : ℝ} [FiniteDimensional ℝ (low Q Δ q)] {j B : ℕ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis T ℝ (low Q Δ q)}
    {f : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal q)}
    {d : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : T → Label h k →₀ ℝ} {d₀ : T → Mobius.Table.Outside →₀ ℝ}
    (t : Template sp e f d h k L B j c₀ d₀ v₀)

open Critical.Interaction (OrthogonalLaw)
open Letter.Period.Magnetic.Print (scaled)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn (Sampled)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem sampled_on
    (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto z l (𝓝 0))
    (hs : ∀ᶠ i in l, (fun j => g j (z i)) = 0)
    (ha : ∀ᶠ i in l, Data (P i) (y.kernel (z i)) (y.exponent (z i)))
    (ho : ∀ᶠ i in l, OrthogonalLaw (P i))
    {Y : Family → R} {D : Module.End R (T → R)} {θ : Wide}
    (hd : ∀ v, Mark.gram t.frame u.form (D v) = v)
    (hp : t.book.Printed u.form D t.frame Y)
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} (hx : AnalyticAt ℝ x 0)
    (hr : ∀ i, Realizes a.drift (scaled t.frame (t.gain.raised Y) θ.val i) (fun v => x v i)) :
    ∀ᶠ i in l, Sampled t θ (x (z i)) := by
  have hu := y.unit t.result.valid t.result.control.unit
  have hm := y.physical.printed_on (η := θ) t.gain hu hd hp hi hg a.experiment.zero hx hr t.result.valid.fit
  filter_upwards [hs,ha,ho,hz.eventually (y.reads hi hg),hz.eventually hm]
    with i hs' ha' ho' hr' hm'
  have hr'' := hr' hs' ha'.conformal
  have he := hr''.law_eq ha'.conformal
  have hp' := hm' hs' (by rw [he]; exact law_similar ha'.conformal)
    (by rw [he]; exact hr''.empty)
  rw [he] at hp'
  exact ⟨P i,y.kernel (z i),y.exponent (z i),_,ha',ho',hp'⟩

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
