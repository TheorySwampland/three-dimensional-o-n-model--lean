module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Specification
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! A common cost for the two orientations of a pair of labels in a
small box, including coincident labels. The box used to predict the
pair has twice the radius and one further wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian (betaChi twoPoint)
open Dose (arm pair)
open Detect (prediction)

variable {ν : Collision.State} {β : ℝ} {r R : ℕ} {x y : Site} {q : Charge Site}

theorem size_inv (β : ℝ) (q : Charge Site) (r : ℕ) : size β q⁻¹ r = size β q r := by
  have h₀ : part q⁻¹ 0 = part q 0 := by
    funext σ
    change ((↑((turn q σ)⁻¹) : ℂ)).re = (turn q σ : ℂ).re
    rw [Circle.coe_inv_eq_conj,Complex.conj_re]
  have h₁ : part q⁻¹ 1 = (-1:ℝ) • part q 1 := by
    funext σ
    change ((↑((turn q σ)⁻¹) : ℂ)).im = (-1:ℝ) * (turn q σ : ℂ).im
    rw [Circle.coe_inv_eq_conj,Complex.conj_im,neg_one_mul]
  rw [size,h₀,h₁,Detect.prediction_smul,abs_neg,abs_one,one_mul]
  rfl

theorem Local.inv (h : Local q R) : Local q⁻¹ R := fun _ _ he => congrArg Inv.inv (h he)

theorem Local.pow (h : Local q R) (m : ℕ) : Local (q^m) R := by
  intro σ τ he
  simp only [turn,ContinuousMonoidHom.pow_apply]
  exact congrArg (· ^ m) (h he)

theorem local_spin (hx : x ∈ box r) : Local (evaluation x) r :=
  fun _ _ he => congrArg point (he x hx)

def reach (β : ℝ) (r : ℕ) : ℝ := arm β (box (r-1)) 0

theorem reach_nonneg (hβ : 0 ≤ β) (r : ℕ) : 0 ≤ reach β r :=
  Dose.arm_nonneg hβ (mem_box_norm.mpr (by simp))

theorem arm_local (hβ : 0 ≤ β) (hx : x ∈ box r) :
    arm β (box (2*r)) x ≤ reach β r := by
  have h : move x (box (r-1)) ⊆ box (2*r) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    exact add_mem_double_box hx (Cut.box_subset (Nat.sub_le r 1) hy)
  rw [reach,← Dose.arm_translate β _ x]
  refine Dose.arm_antitone hβ h ?_
  simpa using (mem_move x 0).mpr (show (0:Site) ∈ box (r-1) from mem_box_norm.mpr (by simp))

def pairCost (β : ℝ) (r : ℕ) (x y : Site) : ℝ :=
  twoPoint (freeState β) (x-y) + 2 * reach β r ^ 2

theorem pairCost_nonneg (hβ : β ∈ Set.Ioc 0 betaChi) (r : ℕ) (x y : Site) :
    0 ≤ pairCost β r x y :=
  add_nonneg ((free_regular hβ).nonneg _) (by positivity)

private theorem twice (h : x ∈ box r) : x ∈ box (2*r) := Cut.box_subset (by omega) h

theorem aligned_pair (hβ : 0 ≤ β) (hx : x ∈ box r) (hy : y ∈ box r) :
    pair (plusLaw β (box (2*r))) y x ≤ pairCost β r x y := by
  refine (Dose.pair_plus_le hβ (twice hy) (twice hx)).trans (add_le_add
    (Dose.pair_free_le hβ (twice hy) (twice hx)) ?_)
  have h := mul_le_mul (arm_local hβ hy) (arm_local hβ hx)
    (Dose.arm_nonneg hβ (twice hx)) (reach_nonneg hβ _)
  nlinarith only [h,sq_nonneg (reach β r)]

theorem mixed_cost (hβ : β ∈ Set.Ioc 0 betaChi) (hx : x ∈ box r) (hy : y ∈ box r) (m : ℕ) :
    size β (evaluation x / evaluation y * evaluation x ^ m) (2*r+1) ≤
      (m+1).factorial * pairCost β r x y * reach β r ^ m := by
  have h := size_opposite (r := 2*r+1) hβ.1.le (twice hx) (twice hy) m
  rw [Nat.add_sub_cancel] at h
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (aligned_pair hβ.1.le hx hy)
    (Nat.cast_nonneg _)) (pow_le_pow_left₀ (Dose.arm_nonneg hβ.1.le (twice hx))
      (arm_local hβ.1.le hx) _) (pow_nonneg (Dose.arm_nonneg hβ.1.le (twice hx)) _)
    (mul_nonneg (Nat.cast_nonneg _) (pairCost_nonneg hβ _ _ _)))

theorem pair_cost (hβ : β ∈ Set.Ioc 0 betaChi) (hx : x ∈ box r) (hy : y ∈ box r) :
    size β (evaluation x / evaluation y) (2*r+1) ≤ pairCost β r x y ∧
    size β (evaluation x * evaluation y) (2*r+1) ≤ pairCost β r x y := by
  refine ⟨by simpa using mixed_cost hβ hx hy 0,?_⟩
  have h := size_same (r := 2*r+1) hβ.1.le (twice hx) (twice hy)
  rw [Nat.add_sub_cancel,mul_assoc] at h
  have hh := mul_le_mul (arm_local hβ.1.le hx) (arm_local hβ.1.le hy)
    (Dose.arm_nonneg hβ.1.le (twice hy)) (reach_nonneg hβ.1.le _)
  rw [← sq] at hh
  exact (h.trans (mul_le_mul_of_nonneg_left hh zero_le_two)).trans
    (le_add_of_nonneg_left ((free_regular hβ).nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
