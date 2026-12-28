module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Fluctuation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Hellinger
import Mathlib.Tactic.Ring

/-! The signed approximation is made to the density before taking
its square root. A single difference and a spatial average then
control the squared Hellinger distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}
open Smoothing (price price_one)

theorem square_le (hν : IsFreeBoundaryState betaChi ν)
    (r d : ℕ) (o : Site) (hb : 1 ≤ b) (hs : 1 ≤ s) (σ : SpinConfiguration 2) :
    square.score betaChi ν (move o (box d)) (move o (box r)) σ ≤
      price b * (detail ν r d o b s 1 σ +
        pointFactor b * square.block ν r (move o (box d)) o (b * s) σ) := by
  have hi : Integrable (fun y => |smooth ν r d o b s (σ,y) - smooth ν r d o b 1 (σ,y)|)
      (base ν (box r)) :=
    ((smooth_at _ _ _ _ _ _ _).sub (smooth_at _ _ _ _ _ _ _)).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj := square.integrable_gap ν r d o b s σ
  have H : (∫ y, ∑ x ∈ box (b * s), |w b s x| *
      square.gap (table ν r d o x (σ,y)) 1 ∂base ν (box r)) ≤
        pointFactor b * square.block ν r (move o (box d)) o (b * s) σ :=
    square.summed_gap hν _ _ b hs o σ
  have he : square.score betaChi ν (move o (box d)) (move o (box r)) σ =
      ∫ y, square.gap (table ν r d o 0 (σ,y)) 1 ∂base ν (box r) := by
    rw [← square.moving_score hν]
    simp only [table, Function.uncurry_apply_pair, add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl H)
    (zero_le_one.trans (price_one b)))
  rw [he, detail, ← integral_add hi hj, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => square.gap_nonneg _ _)
    ((hi.add hj).const_mul _) (ae_of_all _ fun y => ?_)
  simpa only [Pi.add_apply, gap, Real.sqrt_one, smooth, Smoothing.unit hb] using
    Smoothing.hellinger hb hs (fun x => table ν r d o x (σ,y))
      (fun x => (table_pos _ _ _ _ _ _).le)

theorem detail_upper (hν : IsFreeBoundaryState betaChi ν)
    (hb : 1 ≤ b) (hd : 128 * r ≤ d) (o : Site)
    (hs : 1 ≤ s) (hu : 64 * b * s ≤ d) (σ : SpinConfiguration 2) :
    detail ν r d o b s 1 σ ≤ 4 * pointFactor b := by
  have hw := fluctuation_upper hν hb hd o hs hu σ
  have ht := fluctuation_upper hν hb hd o (s := 1) le_rfl
    ((Nat.mul_le_mul_left _ hs).trans hu) σ
  exact (detail_le ν r d o b s 1 σ).trans ((add_le_add hw ht).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
