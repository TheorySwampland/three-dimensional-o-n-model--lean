module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Align
import Mathlib.Tactic.NormNum

/-! Close the physical comparison for two actual templates.
The detector may be constructed with any larger local radius.
The fixed choice here only serves the column projection. -/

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


open Flow.Joint.Arc (Bare Match)
variable {d' : κ → Outside →₀ ℝ}
    (g : Template σ e u y R q (width m) j (averaged σ.system σ.orthogonal e c)
      (averaged σ.system σ.orthogonal e d'))
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}

open NonGaussian Filter MeasureTheory Module Reference Letter Selection.Residue
open UniqueCFT.Rigidity.Arc (scalar complexSeries QuotientRing)
open Selection.Path
open Speed.Depth.Radial.Magnetic.Word
open Letter.Period.Magnetic.Print (scaled)
open scoped Topology

variable [Nonempty κ] {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {s₀ ℓ β : ℝ} {η v₀ : Flow.Wide} {γ δ : ℝ}
    {B : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {x : ℕ → Modes v} {z₀ : ℕ → Table.Map g.frame.Tone}

set_option maxHeartbeats 2600000 in
include hd hX in
theorem of_templates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (he : Low.Outer v)
    (hm : ∀ M, ∃ G : Matrix (Fin r) (Fin r) (Period.Separated.Quotient a.drift M),
      Gᵀ = G ∧ G * a.measured M n.increment = (a.measured M n.increment)ᵀ * G ∧
      G.map (Period.Separated.residue a.experiment.zero) = 1)
    (hu : 0 < η.val) (hs : η.val ≤ 1/10) (hb : v₀.val = η.val*(1/2))
    (hbu : v₀.val < η.val) (hg : η.val < γ) (hδ : 0 < δ) (ht : γ+2*δ ≤ 1)
    (hc : w.seed.Cubic) {l : ℕ} (hl : 0 < l) (hpow : width m = b^l)
    (hY : g.book.Printed w.form B g.frame Y)
    (h₁ : ∀ (v : Flow.Wide) i, constantCoeff (scaled f.frame X v.val i) =
      f.frame.slice (table f.result) v.width i)
    (h₂ : ∀ (v : Flow.Wide) i, constantCoeff (scaled g.frame Y v.val i) =
      g.frame.slice (table g.result) v.width i)
    (hF : ∀ M, Bare f.result.solution a.drift a.inverse X M (f.cubic w n M))
    (hG : ∀ M, Bare g.result.solution a.drift a.inverse Y M (g.cubic w n M))
    (hD : ∃ L, AnalyticAt ℝ L (f.frame.slice (table f.result) η.width) ∧
      Flow.Joint.Arc.Reads a.drift (table f.result) X η L)
    (hx : ∃ z : ℕ → Modes v, Tendsto z atTop (𝓝 0) ∧ z =ᶠ[Depth.visit ν S p Q s₀ ℓ] x)
    (h₀ : Identify.Reads hν g.frame η.val (mesh s₀ ℓ) z₀)
    (hr : ∀ Z : (Fin r → ℝ) → Table.Map g.frame.Tone, AnalyticAt ℝ Z 0 →
      Z 0 = g.frame.slice (table g.result) v₀.width →
      (∀ i, complexSeries (Fin r) (scaled g.frame Y v₀.val i) - scalar (fun x => Z x i) ∈
        forceIdeal (fun k => complexSeries (Fin r) (a.drift k))) →
      ∃ z ρ, Returns s a g.result.data η γ
        (g.frame.widen v₀.val η.val ∘ Z ∘ s.orthonormalBasis.toBasis.equivFunL)
        ν S p H β s₀ ℓ z₀ z ρ x) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  have hq : (1:ℝ)/3 ≤ 7/16 := by norm_num
  have hq' : (7:ℝ)/16 < 1/2 := by norm_num
  have h := f.room hq hq' hs
  let π := f.placement (7/16) hq
  obtain ⟨ha⟩ := f.aligned w n hd hX h π g hc hl hpow hu hs h₁ hF hG
  have hbase := Flow.Joint.Change.transition_base f.result g.result h π
    (f.protect.trans g.protect.symm) (Eliminate.realize_turn σ.system σ.orthogonal e d)
  have hC := Flow.Joint.Change.transition_analytic f.result g.result h π
  have hk : Flow.Joint.Detect.Covers (scaled f.frame X v₀.val) (scaled g.frame Y v₀.val) :=
    fun _ => Flow.Joint.Detect.reprint w g.period g.result.valid.fit hY hX hd
  exact of_match s a n f.result.solution g.result.solution g.result.data
    hν hS hp hw hQ hℓ hβ hH hv he hm hu hs hb hbu hg hδ ht h₁ h₂ hbase hC ha hD hk hx h₀ hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
