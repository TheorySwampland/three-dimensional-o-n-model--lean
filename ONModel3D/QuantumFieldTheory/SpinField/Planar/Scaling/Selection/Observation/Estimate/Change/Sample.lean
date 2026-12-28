module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Difference

/-! # Uniform data at each sampled Gaussian mesh -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress.Fixed.Construction.Mesh.Grid
open Stress.Fixed.Construction.Mesh renaming sample → measured

variable {ν : Law} {g : ℕ → ℝ} {A C q B K : ℝ} {k n m : ℕ}

theorem reading_data (hν : IsFreeBoundaryState betaChi ν) (W : Window) (H : Marks)
    (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ length g n) (hM : 1 ≤ depth A (g n)) :
    TensorData (reading (Net.reading W ν H k) g A n) := by
  have hv := sample_translates hν W H hk hℓ hM (le_refl 102)
  exact ⟨smooth_cubic (tensor_cubic _) _, smooth_trace (tensor_trace _) _,
    smooth_symmetric (tensor_symmetric _) _, fun i j => (hv.average _ i j).bounded⟩

def gridCost (W : Window) (k : ℕ) : ℝ := 8 * max (Net.bound W k) (entryPrice W k 2)

theorem gridCost_pos (W : Window) (hk : 4 ≤ (k:ℝ)) : 0 < gridCost W k :=
  mul_pos (by norm_num) ((Net.bound_pos W hk).trans_le (le_max_left ..))

theorem same {t : ℕ → ℝ} (hn : 0 < n) (hp : 0 < t n) (hu : t n ≤ 1) :
    Adjacent t n n :=
  ⟨hn,le_rfl,by omega,hp,hu,le_rfl,by linarith only [hp]⟩

theorem length_le_radius (hM : 1 ≤ depth A (g n)) (hℓ : 0 ≤ length g n) (hC : 1 ≤ C) :
    length g n ≤ (reportRadius g C A n : ℝ) := by
  exact ((le_mul_of_one_le_left hℓ hC).trans
    (le_mul_of_one_le_right (by positivity) hM)).trans (Nat.le_ceil _)

theorem radius_le (hM : 1 ≤ depth A (g n)) (ht : 0 < g n) (ht' : g n ≤ 1)
    (hC : 1 ≤ C) : radius g n ≤ reportRadius g C A n := by
  have hh : 0 ≤ length g n := mul_nonneg (Nat.cast_nonneg _) ht.le
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.floor_le (by positivity : 0 ≤ (n:ℝ) * g n ^ 8)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le ht' (by decide : 8 ≠ 0))
      (Nat.cast_nonneg n)).trans (length_le_radius hM hh hC))

theorem local_price (ha : Adjacent g n m) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hK : 8 * B ≤ K) (hq : 24 ≤ q) :
    B * (length g n)⁻¹^3 * depth A (g n)^(24:ℝ) ≤
      K * intensity m (g m) (depth A (g m)) q := by
  have hM := depth_one hA ha.fine (ha.decrease.trans ha.coarse)
  have ht := zero_lt_one.trans_le hM
  have hp := ha.fine
  have hℓ : 0 ≤ length g m := by unfold length; positivity
  have h := ha.local_compare hA hB (by norm_num : 0 ≤ (24:ℝ))
  refine h.trans ?_
  rw [← mul_assoc,← mul_assoc,intensity,← mul_assoc K]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity))
    (Real.rpow_le_rpow_of_exponent_le hM hq) (by positivity)
    (mul_nonneg ((by positivity : 0 ≤ 8*B).trans hK) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
