module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divide a single marked letter by its first magnetic
coefficient. At the reference parameter the residual then
decays by the difference of the two propagation exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

structure Signal (A : Type) [Fintype A] (F : Frame κ) (u Δ σ : ℝ) where
  R : Letter.Period.Magnetic.Report.Replacement F u Δ σ
  mark : Fin 2 → A → ℝ
  input : ℕ → A → Mass F u
  positive : 0 < σ
  amplitude : ∃ ε > (0:ℝ), ∀ᶠ i in atTop, ε ≤ |R.scalar mark R.base (input i)|
  bounded : ∃ M > (0:ℝ), ∀ᶠ i in atTop, ∀ c, ‖Letter.Period.Magnetic.Report.colors mark (input i) c‖ ≤ M

namespace Signal

variable (s : Signal A F u Δ σ)

def factor (i k : ℕ) :=
  s.R.factor s.R.base ^ k / s.R.scalar s.mark s.R.base (s.input i)

def piece (i k : ℕ) (c : Fin 2) :=
  s.factor i k • (s.R.main k c s.R.base (s.R.scalar s.mark s.R.base (s.input i)) +
    s.R.rest s.mark k c s.R.base (s.input i))

theorem difference (i : ℕ) {k : ℕ} (hk : k ≠ 0) (c : Fin 2)
    (ha : s.R.scalar s.mark s.R.base (s.input i) ≠ 0) :
    s.piece i k c - s.R.leg c s.R.base =
      s.factor i k • s.R.residual k s.R.base (Letter.Period.Magnetic.Report.colors s.mark (s.input i) c) := by
  have hb : 0 < s.R.factor s.R.base := s.R.initial.symm ▸
    Real.rpow_pos_of_pos F.ratio.property _
  rw [piece,s.R.compressed s.mark hk,smul_add,smul_smul,smul_smul]
  have he : s.factor i k * (s.R.factor s.R.base)⁻¹^k *
      s.R.first s.R.base (Letter.Period.Magnetic.Report.colors s.mark (s.input i)) = 1 := by
    change _ * s.R.scalar s.mark s.R.base (s.input i) = _
    rw [factor,mul_right_comm,div_mul_cancel₀ _ ha,← mul_pow,mul_inv_cancel₀ hb.ne',one_pow]
  rw [he,one_smul,add_sub_cancel_left]

theorem shrinks {ι : Type} {l : Filter ι} {b k : ι → ℕ}
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop) (c : Fin 2) :
    Tendsto (fun i => s.piece (b i) (k i) c) l (𝓝 (s.R.leg c s.R.base)) := by
  obtain ⟨ε,hε,ha⟩ := s.amplitude
  obtain ⟨M,hM,hm⟩ := s.bounded
  obtain ⟨D,hD,hd⟩ := s.R.decay
  replace ha := hb.eventually ha
  replace hm := hb.eventually hm
  let B := F.ratio.val
  have hb : 1 < B := by
    unfold B Frame.ratio
    exact one_lt_pow₀ F.period_gt F.long_pos
  have hp := zero_lt_one.trans hb
  let q := B^Δ * (B^(Δ+2*σ))⁻¹
  have hq : q < 1 := by
    unfold q
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt hb (by linarith only [s.positive])
  have hq' : 0 ≤ q := by unfold q; positivity
  have hu := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq' hq).comp hk).const_mul (ε⁻¹*D*M)
  rw [mul_zero] at hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [ha,hm,hk.eventually (eventually_gt_atTop 0)] with i hi hM' hn
  rw [s.difference (b i) hn.ne' _ (abs_pos.mp (hε.trans_le hi)),norm_smul,Real.norm_eq_abs,
    factor,abs_div,s.R.initial,abs_of_pos (by positivity)]
  have hf := div_le_div_of_nonneg_left (pow_nonneg (Real.rpow_pos_of_pos hp Δ).le (k i)) hε hi
  have hr := (s.R.residual _ _).le_of_opNorm_le (hd (k i))
    (Letter.Period.Magnetic.Report.colors s.mark (s.input (b i)) c)
  refine (mul_le_mul hf (hr.trans (mul_le_mul_of_nonneg_left (hM' c)
    (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  change _ = ε⁻¹*D*M * ((B^Δ * (B^(Δ+2*σ))⁻¹)^(k i))
  rw [mul_pow]
  unfold B
  ring

end Signal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
