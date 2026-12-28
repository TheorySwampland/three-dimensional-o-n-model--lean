module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Enlarge

/-! # The stationary Gaussian mesh at an arbitrary report fraction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Stress.Fixed.Construction.Mesh.Grid (Law Input Controlled)
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid

variable {ν : Law} {U : Raw} {g : ℕ → ℝ} {A B C : ℝ} {r s k n : ℕ}

theorem Translates.enlarge (h : Translates ν U r B) (hrs : r ≤ s) :
    Translates ν U s B := by
  intro l v hv i j
  have hb := h l v hv i j
  have hle : r+l ≤ s+l := Nat.add_le_add_right hrs _
  refine ⟨hb.nonneg,hb.bounded,dependsOn_box_mono hle hb.support,fun μ hμ => hb.moment μ ?_⟩
  rcases hμ with hμ | ⟨a,ha,e⟩
  · exact Or.inl hμ
  exact Or.inr ⟨a,hle.trans ha,e⟩

theorem net_reach (hℓ : 4 ≤ length g n) (hM : 1 ≤ depth A (g n)) (hC : 102 ≤ C) :
    Net.reach (length g n) (depth A (g n)) ≤ reportRadius g C A n :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))

theorem sample_translates (hν : IsFreeBoundaryState betaChi ν) (W : Window) (H : Marks)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ length g n) (hM : 1 ≤ depth A (g n)) (hC : 102 ≤ C) :
    Translates ν (Construction.Mesh.sample (Net.reading W ν H k) g A n) (reportRadius g C A n)
      (entryPrice W k 2 * (length g n)⁻¹ ^ 3 * depth A (g n) ^ (24:ℝ)) := by
  rw [Real.rpow_ofNat]
  exact (net_translates hν W H hk hℓ hM).enlarge (net_reach hℓ hM hC)

theorem sample_local (hν : IsFreeBoundaryState betaChi ν) (W : Window) (H : Marks)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ length g n) (hM : 1 ≤ depth A (g n)) (hC : 102 ≤ C) :
    Local ν (Construction.Mesh.sample (Net.reading W ν H k) g A n) (reportRadius g C A n)
      (Net.bound W k * (length g n)⁻¹ ^ 3 * depth A (g n) ^ (24:ℝ)) := by
  rw [Real.rpow_ofNat]
  refine Local.enlarge ?_ (net_reach hℓ hM hC)
  exact (Net.valid_plan W H hν hk hℓ hM).local_bound hν (Signal.rate_pos _)
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)) hM (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
