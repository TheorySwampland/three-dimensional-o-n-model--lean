module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Admits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Base

/-! Each high template uses the same physical formal field. Bare equations at all stationary orders suffice for the common extension. -/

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

open Filter

variable {t₀ t₁ : ℝ} [Nonempty κ] {ν : Collision.State} {S : LatticeFamily} {φ : RealTest}
    {θ : Flow.Wide}


set_option maxHeartbeats 3000000 in
include hd hX h p in
theorem Template.admits (hc : w.seed.Cubic) {l : ℕ} (hl : 0 < l) (he : width m = b^l)
    (hu : η.val ≤ 1/10) (hθ : 0 < θ.val) (hw : θ.val < η.val)
    (h₀ : ∀ (v : Flow.Wide) i, constantCoeff (Print.scaled f.frame X v.val i) =
      f.frame.slice (table f.result) v.width i)
    (hF : ∀ M, Bare f.result.solution a.drift a.inverse X M (f.cubic w n M))
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hf : φ ≠ 0) (hQ : Q ∈ clusterLaws ν S φ)
    (ho : Low.Outer v)
    (hm : ∀ M, ∃ H : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M),
      Hᵀ = H ∧ H * a.measured M n.increment = (a.measured M n.increment)ᵀ * H ∧
      H.map (Letter.Period.Separated.residue a.experiment.zero) = 1)
    (hD : ∃ L, AnalyticAt ℝ L (f.frame.slice (table f.result) η.width) ∧
      Flow.Joint.Arc.Reads a.drift (table f.result) X η L)
    (hG : ∀ (δ : ℝ), 3 ≤ δ → ∀ P : ℝ, δ < P → ∀ [FiniteDimensional ℝ (low Q Δ P)]
      (N L : ℕ) (ε : OrthonormalBasis (Fin N) ℝ (low Q Δ P))
      (ψ : OrthonormalBasis (Fin L) ℝ (sector σ.system σ.orthogonal P))
      (x : Fin N → Label t₀ t₁ →₀ ℝ), ∀ᶠ j : ℕ in Filter.atTop,
      ∀ (y₀ : Fin N → Outside →₀ ℝ)
      (t : Flow.Grade.Template σ ε ψ y t₀ t₁ q (width m) j x y₀
        ((((width m):ℝ)^j)^δ / (((width m):ℝ)^j)^3)),
      let _ := t.nonempty
      t.spacious → t.PointRows → ∀ (D : Module.End (MvPowerSeries (Fin r) ℝ)
          (Fin N → MvPowerSeries (Fin r) ℝ)) (Y : Flow.Family → MvPowerSeries (Fin r) ℝ),
        (∀ z, gram t.frame w.form (D z) = z) → t.book.Printed w.form D t.frame Y →
        (∀ (v : Flow.Wide) i, constantCoeff (Print.scaled t.frame Y v.val i) =
          t.frame.slice t.result.table v.width i) →
        ∀ M, Bare t.result.solution a.drift a.inverse Y M (graded w n M t)) :
    Flow.Grade.Survey.Admits (sp := σ) w y t₀ t₁ q (width m) := by
  intro δ hδ P hP hfin N L ε ψ x
  filter_upwards [hG δ hδ P hP N L ε ψ x] with j hj y₀ t hs
  let _ := t.nonempty
  obtain ⟨D',hd',hr⟩ := w.formal_inverse t.result.valid t.result.control.dual'
  have hY := Print.canonical_printed t.book t.frame w.form D'
  have h₁ := w.slice t.result.valid t.book_ends hr t.result.solution.steady hY
  exact ⟨θ,_,D',hw.le.trans hu,hd',hY,
    f.high_extension w n hd hX h p t.withPoint hc hl he hu hθ hw h₀ h₁ hF
      (hj y₀ t.withPoint hs t.withPoint_rows D' _ hd' hY h₁) hν hS hf hQ ho hm hD⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
