module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Sampled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Representative

/-! Select the high chart before the arc and the order. Each real sample uses the given physical law on the low survey. -/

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

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (ChartPrint)

theorem sampled_curves
    (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {Y : Family → R} {D : Module.End R (T → R)} {θ : Wide}
    (hd : ∀ v, Mark.gram t.frame u.form (D v) = v)
    (hp : t.book.Printed u.form D t.frame Y)
    (ht : t.gain.Extends a.drift Y θ) :
    ∃ x, (∀ M, ChartPrint t.gain a.drift Y M θ x) ∧
      ∀ γ : ℝ → Fin r → ℝ, γ 0 = 0 → AnalyticAt ℝ γ 0 →
      (x ∘ γ) 0 = t.frame.slice t.gain.sheet θ.width ∧ AnalyticAt ℝ (x ∘ γ) 0 ∧
      ∀ (I : Type*) (l : Filter I) (w : I → ℝ) (P : I → FieldLaw 2),
      Tendsto w l (𝓝[≠] 0) →
      (∀ᶠ i in l, (fun j => g j (γ (w i))) = 0) →
      (∀ᶠ i in l, Data (P i) (y.kernel (γ (w i))) (y.exponent (γ (w i)))) →
      (∀ᶠ i in l, OrthogonalLaw (P i)) →
      ∀ᶠ i in l, Sampled t θ ((x ∘ γ) (w i)) := by
  obtain ⟨x,hx,hr⟩ := ht.charts a.experiment.zero
  refine ⟨x,hx,?_⟩
  intro γ hγ ha
  refine ⟨by rw [Function.comp_apply,hγ,(hx 0).base],(hx 0).analytic.comp_of_eq ha hγ,?_⟩
  intro I l w P hw hs hv ho
  have hz : Tendsto (γ ∘ w) l (𝓝 0) := by
    have hh := ha.continuousAt.tendsto.comp (hw.mono_right nhdsWithin_le_nhds)
    rwa [hγ] at hh
  exact y.sampled_on t hi hg hz hs hv ho hd hp (hx 0).analytic hr

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
