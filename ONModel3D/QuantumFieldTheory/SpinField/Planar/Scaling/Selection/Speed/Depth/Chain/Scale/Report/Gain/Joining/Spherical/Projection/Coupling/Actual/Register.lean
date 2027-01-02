module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Configure
import Mathlib.Tactic.Linarith

/-! A single registration model serves the measured stations, terminal
exterior and microscopic embedding. Its minimum cost remains free until
all additional price conditions have been chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Calibration.Parent.Seed
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (UnitTwoPoint Kernel)
open Filter
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Registration
open Pressure.Convolution.Raw (Priced)
open Footprint (SeedPair)
open Mixed.Magnetic (mark width)

variable {U K ε C : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)

structure Registered (μ : Wide) (C U K ε : ℝ)
    (M : Model t.frame) (s : Spacing) : Prop where
  configured : Patch.Raw.Configured M K s t.gain t.book μ C (bound X) Δ
  loss : M.loss = ε
  guard : M.guard = 16*(U*t.frame.period)
  enough : 64*M.guard ≤ t.frame.ratio.val
  size : 24 ≤ K
  marked : M.mark = mark t.gain μ
  seed : Nonempty (SeedPair M sp c (128*K)⁻¹)
  priced : ∀ r : ℝ, 0 < r → r ≤ 1 → M.radius*r ≤ 1 → ∃ B : ℝ,
    ∀ (b : Grade.Raw t.gain t.book μ C (bound X) Δ) {I : Type}
      (v : I → Atlas.Space) (w : Finset I), Priced b M v r w B

include J in
theorem register (hU : t.frame.protect ≤ U) (hF : Fit {t.frame with protect := U})
    (hl : 12 ≤ l) (hK : 24 ≤ K) (hm : Margin t.frame X.F K kit.σ ε)
    (hμ : μ.val * Mixed.Pocket.surface (width t.frame t.book) ≤ ε)
    (C C₀ : ℝ) :
    ∃ (M : Model t.frame) (s : Spacing), C₀ ≤ M.cost ∧ Registered t c μ C U K ε M s := by
  have hb : t.book.hi ≤ 1/12 := t.small.trans (by unfold Mobius.Table.unit; norm_num)
  have hj : 12 ≤ t.frame.long := by rw [t.long]; exact hl
  have hk : 16 ≤ K := by linarith only [hK]
  obtain ⟨M,s,hε,hg,hmark,hcost,hc,hp⟩ := Pressure.Convolution.Raw.joint_configure
    t.gain t.book μ C (bound X) Δ C₀ t.result.valid.fit hU hF t.book_ends hb
    (by omega) hk hm.positive hm.arms μ.le_one hμ
  refine ⟨M,s,hcost,hc,hε,hg,Unroll.guard_ratio hF hj hg,hK,hmark,?_,hp⟩
  exact Footprint.microscopic M sp c J.period.symm (ratio t J)
    (by rw [hε]; exact hm.area) (by rw [hε]; exact hm.analytic) hk

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
