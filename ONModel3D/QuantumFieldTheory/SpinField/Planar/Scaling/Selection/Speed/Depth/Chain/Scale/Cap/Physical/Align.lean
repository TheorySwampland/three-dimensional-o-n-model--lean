module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Matched

/-! Put the two physical velocity equations in the same coordinates.
The first jet gives enough information to form the detector matrix
without choosing any inverse in advance. -/

public section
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
    {R : Spacing} {q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {b j : ℕ}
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
variable [Nonempty κ] {d' : κ → Outside →₀ ℝ}
    (g : Template σ e u y R q (width m) j (averaged σ.system σ.orthogonal e c)
      (averaged σ.system σ.orthogonal e d'))
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}

set_option maxHeartbeats 2300000 in
include hd hX in
theorem Template.aligned (hc : w.seed.Cubic) {l : ℕ} (hl : 0 < l) (he : width m = b^l)
    (hη : 0 < η.val) (hu : η.val ≤ 1/10)
    (h₀ : ∀ (v : Flow.Wide) i, constantCoeff (Print.scaled f.frame X v.val i) =
      f.frame.slice (table f.result) v.width i)
    (hF : ∀ M, Bare f.result.solution a.drift a.inverse X M (f.cubic w n M))
    (hG : ∀ M, Bare g.result.solution a.drift a.inverse Y M (g.cubic w n M)) :
    Nonempty (Match f.result.solution g.result.solution a.experiment.zero a.inverse
      (fun M => a.measured M n.increment) X Y η l (transition f.result g.result h p)) := by
  have hf (M) := Flow.Joint.Arc.available f.result.solution a.experiment.zero h₀
    (I := a.inverse) (fun i => ⟨_,hF i⟩) M
  have hp (M) {x : (Fin r → ℝ) → Table.Map f.frame.Tone} :=
    f.projection w n hd hX h p hc hl he M (x := x)
  have hunit (M) : IsUnit (f.cubic w n M) := by
    obtain ⟨x,hx,hx₀,ht⟩ := Flow.Joint.Arc.at_width a.experiment.zero h₀ (hf M) hη hu
    exact (hp M hx hx₀ ht).1
  refine ⟨⟨fun M => (hunit M).unit,fun M => g.cubic w n M,hF,hG,
    fun M => f.cubic_fixed w n M,fun M _ hx hx₀ ht => (hp M hx hx₀ ht).2.1,?_⟩⟩
  intro M x hx hx₀ ht
  have hv : (Flow.Joint.left ∘ x) 0 = f.frame.slice (table f.result) η.width := by
    rw [Function.comp_apply,hx₀,Flow.Joint.base,Flow.Joint.left_pair]
    rfl
  have hread := (Flow.Joint.Arc.components (x := x) (X := X) (Y := Y)
    (Z := a.drift) (M := M) (u := η.val) ht).1
  have ho := (hp M ((Flow.Joint.left.analyticAt _).comp hx) hv hread).2.2
  have hpg : g.frame.period = f.frame.period ^ l := by rw [f.period,g.period,he,Nat.cast_pow]
  refine f.cubic_change w n M g h p hx hx₀ ?_
  intro k
  have hO := Flow.Joint.Change.remote g.result.valid.fit (g.placement r₀ h.lower)
    (f.protect.trans g.protect.symm) hpg k
  exact ho _ hO (Flow.Mark.exterior_top g.result.valid.fit k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
