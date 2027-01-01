module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Arm

/-! A physical sample at the initial width transports to all larger widths and all real high operators at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw


open Network Network.Flow Filter Critical
open Network.Eliminate (low Label)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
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
    {η μ θ : Wide} {X : Calibration.High.Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

open Joint.Change (dual pairing)
open Critical.Interaction (OrthogonalLaw Kernel)
open Experiment.Price (rotate)
local notation "Z" => Table.Map t.frame.Tone
local notation "o" => t.result.table
local notation "P₀" => t.frame.slice t.gain.sheet η.width
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

include J in
theorem acts_at (hw : η.val ≤ μ.val) (hμ : μ.val ≤ 1/10) :
    ∀ᶠ x in 𝓝 P₀, Sampled t η x →
      Acts sp e (X.atWidth μ hμ) (X.F.widen η.val μ.val (J.move x)) := by
  let V := X.atWidth μ hμ
  let B := X.F.widen η.val μ.val
  have hj : B (J.move P₀) = V.base := by
    rw [J.initial]
    exact X.F.slice_widen X.stable η μ hw
  have ht : Tendsto (B ∘ J.move) (𝓝 P₀) (𝓝 V.base) := by
    rw [← hj]
    exact (B.continuous.comp J.move.continuous).tendsto _
  filter_upwards [ht.eventually (mounted sp e V t (J.ends.trans t.book_ends))] with x hx hp
  obtain ⟨w,hv⟩ := real_transport t (J.atWidth t.result.solution.steady μ hμ)
    (Sampled.widen t hw hp)
  have hs : ∃ w : Calibration.High.Interpret.Stamp V.h V.m.a V.o
      (J.move (t.frame.widen η.val μ.val x)),
      Cube.PhysicalLaw V (J.move (t.frame.widen η.val μ.val x)) w := ⟨w,hv⟩
  rw [J.move_widen t.result.solution.steady hw] at hs
  exact hs.elim hx

include J in
theorem arc_fixed (hw : η.val ≤ μ.val) (hμ : μ.val ≤ 1/10)
    {x : ℝ → Z} (hx : x 0 = P₀) (ha : AnalyticAt ℝ x 0) :
    ∀ᶠ t' in 𝓝 (0:ℝ), Sampled t η (x t') →
      ∀ n v, Turn.Fixed μ v → Turn.Fixed μ ((X.atWidth μ hμ).arc n
        ((X.F.widen η.val μ.val ∘ (J.move ∘ x)) t') v) := by
  have ht := ha.continuousAt.tendsto
  rw [hx] at ht
  filter_upwards [ht.eventually (acts_at t J hw hμ)] with t' ht' hp n v hv g
  exact (ht' hp).arc n g _ _ (hv g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
