module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total
import Mathlib.Tactic.Positivity

/-! A common bound and a first-order difference estimate for
all letters on the actual stationary branch, at their microscopic
scale and stronger initial width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Filter Finset
open scoped Topology
open Network.Flow.Slot (Mass)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Initial
open Acceleration.Lag (priceFactor priceFactor_pos)

namespace Shrink

variable {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ D : ℝ}
    {S : Step F u Δ σ m A Θ} {ρ : Group3 →* Equiv.Perm A}
    {Y₀ : A → Mass F u} {U : Table.Map F.Tone → A → Mass F u}
    (n : ℕ) (h : u < 1/2) (hp : 1 ≤ F.protect)
local notation "d" => Subtype.val (Slot.scale F n)

theorem branch (hs : S.Branch (Orbit.project ρ) Y₀ U)
    (g : ℝ → Table.Map F.Tone) (hg : Tendsto g (𝓝 0) (𝓝 S.op.base)) (hd : 0 < D)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), ‖S.op.base - g t‖ ≤ D*‖t‖) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ),
      (∑ i, push n h hp S.η (U (g t) i) = point S.η (unit F (d/2) d {0})) ∧
      (∑ i, push n h hp S.η (U S.op.base i) = ∑ i, push n h hp S.η (U (g t) i)) ∧
      ∀ i, ‖push n h hp S.η (U (g t) i)‖ ≤ C ∧
        ‖push n h hp S.η (U S.op.base i) - push n h hp S.η (U (g t) i)‖ ≤ C * ‖t‖ := by
  obtain ⟨K,hK,V,hV,hv⟩ := Calibration.Stationary.lipschitz hs
  have hu := Calibration.Stationary.total hs
  have hf := priceFactor_pos F S.η n
  let R := priceFactor F S.η n
  have hR : 0 < R := hf
  have hb : 0 ≤ R*‖U S.op.base‖ := by positivity
  have hl : R*(K*D) ≤ R*‖U S.op.base‖ + R*(K*D) := le_add_of_nonneg_left hb
  refine ⟨R*‖U S.op.base‖ + R*(K*D),lt_of_lt_of_le (by positivity) hl,?_⟩
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ‖t‖ ≤ 1 :=
    (continuous_norm.tendsto (0:ℝ)).eventually_le_const (by simp)
  filter_upwards [hg.eventually hu,hg hV,hx,ht] with t ha ha' he ht
  have hf₀ := push_sum n h hp ha.1
  refine ⟨hf₀,(push_sum n h hp hu.self_of_nhds.1).trans hf₀.symm,fun i => ?_⟩
  have ht' := (hv _ (mem_of_mem_nhds hV) _ ha').trans (mul_le_mul_of_nonneg_left he hK.le)
  have hd' : ‖push n h hp S.η (U S.op.base i) - push n h hp S.η (U (g t) i)‖ ≤
      R*(K*D) * ‖t‖ := by
    rw [← map_sub]
    refine ((push n h hp S.η).le_of_opNorm_le (norm_push _ _ _ _) _).trans ?_
    simpa only [R,mul_assoc,Pi.sub_apply] using mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (U S.op.base - U (g t)) i).trans ht') hR.le
  refine ⟨?_,hd'.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg t))⟩
  have hb' := ((push n h hp S.η).le_of_opNorm_le (norm_push _ _ _ _) (U S.op.base i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hR.le)
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hb'
    (hd'.trans (mul_le_of_le_one_right (by positivity) ht)))

end Shrink

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
