module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
public import UniqueCFT.Conformal.Modular.Local
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four copies with a diagonal vacuum. The test vector has the
original entry and two small off-diagonal vacuum entries. Both
amplifications have unit norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance

open Filter MeasureTheory Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Relative (Slot Regular)
open scoped Topology InnerProductSpace Real

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Slot H K) {M : VonNeumannAlgebra H} {x Ω : H} {a b s : ℝ}

def unit : ℝ := (Real.sqrt 2)⁻¹

theorem unit_pos : 0 < unit := by unfold unit; positivity

theorem unit_square : unit^2 = 1/2 := by rw [unit,inv_pow,Real.sq_sqrt zero_le_two,one_div]

def scale (s : ℝ) := (Real.sqrt (1+2*s^2))⁻¹

theorem scale_pos (s : ℝ) : 0 < scale s := by unfold scale; positivity

theorem scale_le (s : ℝ) : scale s ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))

theorem scale_square (s : ℝ) : scale s ^ 2 = (1+2*s^2)⁻¹ := by
  rw [scale,inv_pow,Real.sq_sqrt (by positivity)]

theorem scale_zero : scale 0 = 1 := by simp [scale]

theorem scale_continuous : Continuous scale :=
  (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_id.pow 2))))
    |>.inv₀ (by intro s; dsimp; positivity)

def reference (Ω : H) := unit • S.pair Ω Ω

def off (Ω : H) := S.put 0 1 Ω + S.put 1 0 Ω

def mixed (x Ω : H) (s : ℝ) := S.put 0 0 x + s • off S Ω

def sample (x Ω : H) (s : ℝ) := scale s • mixed S x Ω s

theorem flip_reference (Ω : H) : reference S.flip Ω = reference S Ω := rfl

theorem flip_mixed (x Ω : H) (s : ℝ) : mixed S.flip x Ω s = mixed S x Ω s := by
  rw [mixed,mixed,off,off,add_comm (S.put 0 1 Ω)]
  rfl

theorem flip_sample (x Ω : H) (s : ℝ) : sample S.flip x Ω s = sample S x Ω s := by
  rw [sample,sample,flip_mixed]

theorem norm_pair (hΩ : ‖Ω‖ = 1) : ‖S.pair Ω Ω‖^2 = 2 := by
  rw [Relative.Slot.pair,norm_add_sq (𝕜 := ℂ),S.put_inner,S.put_norm,S.put_norm,hΩ]
  norm_num

theorem norm_off (hΩ : ‖Ω‖ = 1) : ‖off S Ω‖^2 = 2 := by
  rw [off,norm_add_sq (𝕜 := ℂ),S.put_inner,S.put_norm,S.put_norm,hΩ]
  norm_num

theorem reference_norm (hΩ : ‖Ω‖ = 1) : ‖reference S Ω‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [reference,norm_smul,Real.norm_of_nonneg unit_pos.le,mul_pow,norm_pair S hΩ,unit_square]
  norm_num

theorem mixed_norm (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1) (s : ℝ) :
    ‖mixed S x Ω s‖^2 = 1+2*s^2 := by
  have hi : ⟪S.put 0 0 x,s • off S Ω⟫_ℂ = 0 := by
    change ⟪S.put 0 0 x,(s:ℂ) • off S Ω⟫_ℂ = 0
    simp [off,S.put_inner]
  rw [mixed,norm_add_sq (𝕜 := ℂ),S.put_norm,hx,hi,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    norm_off S hΩ]
  simp
  ring

theorem sample_norm (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1) (s : ℝ) : ‖sample S x Ω s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [sample,norm_smul,Real.norm_of_nonneg (scale_pos s).le,mul_pow,mixed_norm S hx hΩ,
    scale_square,inv_mul_cancel₀ (by positivity),one_pow]

theorem sample_tendsto (x Ω : H) :
    Tendsto (sample S x Ω) (𝓝[>] 0) (𝓝 (S.put 0 0 x)) := by
  have h : Continuous (sample S x Ω) :=
    scale_continuous.smul (continuous_const.add (continuous_id.smul continuous_const))
  have hz : sample S x Ω 0 = S.put 0 0 x := by
    rw [sample,mixed,scale_zero,zero_smul,add_zero,one_smul]
  exact hz ▸ (h.tendsto 0).mono_left nhdsWithin_le_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance
