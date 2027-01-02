module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Guard.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Probe.Matched

/-! Match the original period with the remote endpoints of the more strongly protected high frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field
open Annulus.Symmetry (sector fixedEigen)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram Book)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Low.Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (w : Fields a α)
    {R : Spacing} {q U : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {b β j : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}

open Letter.Period (Neutral)
open Flow.Joint.Change (array realArray localColumn transition)
open Flow.Slot (table)
open Letter.Period.Magnetic.Germ (sample)
open scoped Matrix

open Flow.Mark (Book view Trace observe)
open Eliminate (averaged)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)

variable (n : Neutral s)
    (f : Template σ e u y R q b 1 (averaged σ.system σ.orthogonal e c)
      (averaged σ.system σ.orthogonal e d))
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hd : ∀ z, gram f.frame w.form (D z) = z) (hX : f.book.Printed w.form D f.frame X)
    {r₀ : ℝ} {η : Flow.Wide} (h : Flow.Slot.Room f.frame r₀ η (f.frame.ratio.val^3))
    (p : Flow.Slot.Placement f.frame r₀)

local notation "S₀" => Flow.Invariant.spread σ e u
local notation "P₀" => Flow.Invariant.fold σ e u

open Flow.Joint.Arc (Bare Match)

variable {ρ ζ : Type} [Fintype ρ] [Fintype ζ]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace ζ] [DiscreteMeasurableSpace ζ]
    {P t₀ t₁ price : ℝ} [FiniteDimensional ℝ (low Q Δ P)]
    {ε : OrthonormalBasis ρ ℝ (low Q Δ P)}
    {ψ : OrthonormalBasis ζ ℝ (sector σ.system σ.orthogonal P)}
    {c₀ : ρ → Label t₀ t₁ →₀ ℝ} {d₀ : ρ → Outside →₀ ℝ}
    (g : Flow.Grade.Template σ ε ψ y t₀ t₁ U β j c₀ d₀ price)
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}

variable [Nonempty κ] [Nonempty ρ]

set_option maxHeartbeats 3200000 in
include hd hX in
theorem Template.guard_match (hU : q ≤ U) (hc : w.seed.Cubic) {l : ℕ} (hl : 0 < l) (he : width m = b^l)
    {k : ℕ} (hb : β = b^k)
    (hη : 0 < η.val) (hu : η.val ≤ 1/10)
    (h₀ : ∀ (v : Flow.Wide) i, constantCoeff (Print.scaled f.frame X v.val i) =
      f.frame.slice (table f.result) v.width i)
    (hF : ∀ M, Bare f.result.solution a.drift a.inverse X M (f.cubic w n M))
    (hG : ∀ M, Bare g.result.solution a.drift a.inverse Y M (period_basis w n M g)) :
    ∃ z : Match f.result.solution g.result.solution a.experiment.zero a.inverse
      (fun M => a.measured M n.increment) X Y η l (Flow.Grade.transition f.result g h p), z.second = fun M => period_basis w n M g := by
  have hf (M) := Flow.Joint.Arc.available f.result.solution a.experiment.zero h₀
    (I := a.inverse) (fun i => ⟨_,hF i⟩) M
  have hp (M) {x : (Fin r → ℝ) → Table.Map f.frame.Tone} :=
    f.projection w n hd hX h p hc hl he M (x := x)
  have hunit (M) : IsUnit (f.cubic w n M) := by
    obtain ⟨x,hx,hx₀,ht⟩ := Flow.Joint.Arc.at_width a.experiment.zero h₀ (hf M) hη hu
    exact (hp M hx hx₀ ht).1
  refine ⟨⟨fun M => (hunit M).unit,fun M => period_basis w n M g,hF,hG,
    fun M => f.cubic_fixed w n M,fun M _ hx hx₀ ht => (hp M hx hx₀ ht).2.1,?_⟩,rfl⟩
  intro M x hx hx₀ ht
  have hv : (Flow.Joint.left ∘ x) 0 = f.frame.slice (table f.result) η.width := by
    rw [Function.comp_apply,hx₀,Flow.Joint.base,Flow.Joint.left_pair]
    rfl
  have hread := (Flow.Joint.Arc.components (x := x) (X := X) (Y := Y)
    (Z := a.drift) (M := M) (u := η.val) ht).1
  have ho := (hp M ((Flow.Joint.left.analyticAt _).comp hx) hv hread).2.2
  have hpg : g.frame.period = f.frame.period ^ k := by rw [f.period,g.period,hb,Nat.cast_pow]
  rw [Flow.Grade.projection f.result g h p a.drift M hx hx₀]
  let Q₁ := Letter.Period.Separated.Quotient a.drift M
  let π₁ := Letter.Period.Separated.project a.drift M
  let V (k : Fin g.frame.ends.count) (i : Fin r) := Germ.sample a.drift M (fun t =>
    Flow.Mark.observe h (table f.result) (Flow.Joint.left ∘ x)
      (g.frame.topWord k Flow.Frame.unit.2) t (localColumn f.result.solution h p
        (Flow.Invariant.spread σ e u) ((Flow.Joint.left ∘ x) t) (Pi.single i 1)))
  let W (k : Fin g.frame.ends.count) :=
    Short.Cubic.row (J := Q₁) M w π₁ (g.frame.topWord k Flow.Frame.unit.2)
  refine Flow.Joint.Arc.Cubic.project (J := Q₁)
    (realArray a.drift M g.result.data.project)
    (realArray a.drift M (Flow.Grade.Fixed.fold σ ε ψ)) g.frame.ends.left V W
    (f.cubic w n M) (Short.Cubic.embedding (J := Q₁) M w π₁ n) ?_
  intro k z
  have hO := Flow.Joint.Change.remote_le g.result.valid.fit (g.placement r₀ h.lower)
    (f.protect.le.trans (hU.trans g.protect.ge)) hpg k
  exact (ho _ hO (Flow.Mark.exterior_top g.result.valid.fit k) z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
