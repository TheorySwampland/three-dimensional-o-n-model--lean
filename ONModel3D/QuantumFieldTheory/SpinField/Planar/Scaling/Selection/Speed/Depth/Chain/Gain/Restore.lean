module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Terminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restore the single current cell in the coarse argument. Its
deterministic effect is small even after taking the first absolute
moment of a signed, locally concentrated velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast gap_symm gap_triangle gap_le surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

open Equator.Window.Ramp.Budget.Plan.Scale
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Selection.Observation.Estimate
open scoped Classical

variable {ν : State} {α C H M z d W A P : ℝ} {l m n : ℕ} {i : Site}
    {F : Observable} {I : Type} {w : I → Site → ℝ}
    {Y : I → Observable} {φ : (I → ℝ) → ℝ}

def collect (l m : ℕ) (w : I → Site → ℝ) (z : ℝ) (Y : I → Observable)
    (σ : SpinConfiguration 2) (a : I) :=
  ∑ j ∈ box m, w a j * (z * cell l (Y a) j σ)

theorem collect_continuous (hy : ∀ a, Continuous (Y a)) :
    Continuous (collect l m w z Y) :=
  continuous_pi fun a => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_const.mul (cell_continuous l (hy a) j))

variable [Fintype I]

theorem collect_erase (hy : ∀ a, Marker ν l (Y a) M)
    (hW : 0 ≤ W) (hw : ∀ a j, j ∈ box m → |w a j| ≤ W/(width m:ℝ)^3)
    (hi : i ∈ box m) (σ : SpinConfiguration 2) :
    ‖collect l m w z Y σ - stencil l m w z Y i 0 σ‖ ≤ W/(width m:ℝ)^3 * |z| := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  rw [Pi.sub_apply,stencil_zero,collect,← Finset.sum_erase_add _ _ hi,
    add_sub_cancel_left,Real.norm_eq_abs,abs_mul,abs_mul]
  exact mul_le_mul (hw _ _ hi)
    (mul_le_of_le_one_right (abs_nonneg _) ((hy a).bound _)) (by positivity) (by positivity)

theorem Remainder.restore (hf : Remainder ν α l F d)
    (hH : 0 < H) (hp : Pin H) (g : Growth ν α C) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hz : |Stair.multiplier ν m l z| ≤ 2) (hi : i ∈ box m)
    (hy : ∀ a, Marker ν l (Y a) M)
    (hW : 0 ≤ W) (hw : ∀ a j, j ∈ box m → |w a j| ≤ W/(width m:ℝ)^3)
    (hc : Continuous φ) (ha : 0 ≤ A) (hφ : ∀ x y, |φ x - φ y| ≤ A * ‖x-y‖) :
    let B := φ ∘ collect l m w z Y
    let T := φ ∘ stencil l m w z Y i 0
    |z| * projected (combine m l) (cell l F i * (B-T)) ≤
      (rate C * H * A * W / width m) * d := by
  intro B T
  let π := freeCube (reference (combine m l))
  let K := A * (W/(width m:ℝ)^3 * |z|)
  have hK : 0 ≤ K := by unfold K; positivity
  have hs (σ : SpinConfiguration 2) : |B σ - T σ| ≤ K :=
    (hφ _ _).trans (mul_le_mul_of_nonneg_left (collect_erase hy hW hw hi σ) ha)
  have h₁ : Continuous B := hc.comp (collect_continuous fun a => (hy a).continuous)
  have h₂ : Continuous T := hc.comp (stencil_continuous fun a => (hy a).continuous)
  have h₃ := cell_continuous l hf.continuous i
  have he : projected (combine m l) (cell l F i * (B-T)) ≤ H*d*K := by
    refine (projected_le (by unfold combine; omega : 1 ≤ combine m l)
      (h₃.mul (h₁.sub h₂))).trans ?_
    have ht : Integrable (fun σ => |cell l F i σ|) π.toMeasure :=
      h₃.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (ht.mul_const K) (.of_forall fun σ => ?_)).trans ?_
    · simp only [Pi.mul_apply,Pi.sub_apply,abs_mul]
      exact mul_le_mul_of_nonneg_left (hs σ) (abs_nonneg _)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hf.local_mean hH hp hm hi) hK
  have hr : z^2 ≤ rate C * (width m:ℝ)^2 := by
    simpa only [Nat.cast_zero,zero_add,one_pow,inv_one,mul_one] using
      near_price g hl hz (n := 0) (by decide)
  have hd : 0 ≤ d := (integral_nonneg fun _ => abs_nonneg _).trans hf.mean
  have hb : 0 < (width m:ℝ) := Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _)
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hr
    (by positivity : 0 ≤ H*d*A*(W/(width m:ℝ)^3))).trans_eq ?_)
  · unfold K
    rw [← sq_abs z]
    ring
  field_simp

open Filter

theorem full (hH : 0 < H) (hp : Pin H) (g : Growth ν α C)
    (I : Type) [Fintype I] (M : ℝ) (hW : 0 ≤ W) (ha : 0 ≤ A)
    {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {l : ℕ} {z d : ℝ} {i : Site} {F : Observable}
        {Y : I → Observable} {w : I → Site → ℝ} {φ : (I → ℝ) → ℝ},
      1 ≤ l → |Stair.multiplier ν m l z| ≤ 2 → i ∈ box m →
      gap 0 i + (width m/N + 1)/100 ≤ m →
      Remainder ν α l F d → (∀ a, Marker ν l (Y a) M) →
      (∀ a j, j ∈ box m → |w a j| ≤ W/(width m:ℝ)^3) →
      Continuous φ → (∀ x, |φ x| ≤ A) → (∀ x y, |φ x - φ y| ≤ A * ‖x-y‖) →
      |z| * projected (combine m l) (cell l F i * (φ ∘ collect l m w z Y)) ≤ ε*d := by
  have hw' : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ width m by unfold width; omega) tendsto_id
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (rate C * H * A * W)).comp hw'
  filter_upwards [eventually_ge_atTop 1,eliminate hH hp g I M hW ha hN (half_pos hε),
    ht.eventually_le_const (half_pos hε)] with m hm hb ht l z d i F Y w φ hl hz hi hr hf hy
      hw hc h₀ hφ
  let B := φ ∘ collect l m w z Y
  let T := φ ∘ stencil l m w z Y i 0
  have h₁ : Continuous B := hc.comp (collect_continuous fun a => (hy a).continuous)
  have h₂ : Continuous T := hc.comp (stencil_continuous fun a => (hy a).continuous)
  have h₃ := cell_continuous l hf.continuous i
  have hd : 0 ≤ d := (integral_nonneg fun _ => abs_nonneg _).trans hf.mean
  have hsum := projected_add (combine m l) (h₃.mul (h₁.sub h₂)) (h₃.mul h₂)
  rw [← mul_add,sub_add_cancel] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add ((hf.restore hH hp g hl hm hz hi hy hW hw hc ha hφ).trans
    (mul_le_mul_of_nonneg_right ht hd)) (hb hl hz hi hr hf hy hw hc h₀ hφ)).trans_eq ?_
  rw [← add_mul,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
