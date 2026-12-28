module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Coefficient
import Mathlib.Tactic.FieldSimp

/-! Trial moments on the original lattice. The upper bound uses
a single translated susceptibility row. The untruncated wired coefficient
is the aligned response averaged over the uniform support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram Finset
open NonGaussian (betaChi twoPoint boxSum)
open NonGaussian.Threshold (axial betaChi_pos twoPoint_nonneg)
open Thermal.Dose (pair arm)
open scoped InnerProductSpace

variable {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {F Λ : Finset Site}
    {r l : ℕ} {a : ℝ}

/-- The second moment comparison needed on the trial support. -/
def PairBound (μ ν : ProbabilityMeasure (SpinConfiguration 2)) (F : Finset Site) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, pair μ x y ≤ twoPoint ν (y - x)

theorem PairBound.full (hν : IsFreeBoundaryState betaChi ν) (F : Finset Site) :
    PairBound ν ν F :=
  fun x _ y _ => (integral_spin_inner_eq (NonGaussian.Threshold.state_of_free hν).stationary
    x y).le

theorem PairBound.local_free (hν : IsFreeBoundaryState betaChi ν) (h : F ⊆ Λ) :
    PairBound (XY.freeLaw betaChi Λ) ν F := by
  rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
  exact fun _ hx _ hy => Thermal.Dose.pair_free_le betaChi_pos.le (h hx) (h hy)

theorem reading_square (μ : ProbabilityMeasure (SpinConfiguration 2)) (F : Finset Site)
    (a : ℝ) :
    (∫ σ, ‖reading F a σ‖ ^ 2 ∂μ.toMeasure) =
      (a / F.card) ^ 2 * ∑ x ∈ F, ∑ y ∈ F, pair μ x y := by
  have he (σ : SpinConfiguration 2) :
      ‖reading F a σ‖ ^ 2 = (a / F.card) ^ 2 *
        ∑ x ∈ F, ∑ y ∈ F, ⟪(σ x).val,(σ y).val⟫_ℝ := by
    rw [reading, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun x _ =>
    integrable_finsetSum _ fun y _ => integrable_spin_inner μ x y)]
  congr 1
  apply sum_congr rfl
  intro x _
  exact integral_finsetSum _ (fun y _ => integrable_spin_inner μ x y)

theorem PairBound.square (h : PairBound μ ν F) (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ x ∈ F, ∀ y ∈ F, y - x ∈ box l) (a : ℝ) :
    (∫ σ, ‖reading F a σ‖ ^ 2 ∂μ.toMeasure) ≤ a ^ 2 * boxSum ν l / F.card := by
  have hr (x : Site) (hx : x ∈ F) : ∑ y ∈ F, pair μ x y ≤ boxSum ν l := by
    refine Finset.sum_le_sum_of_injOn (fun y => y - x)
      (fun _ _ _ _ e => sub_left_inj.mp e) ?_ (h x hx) (fun _ _ _ => twoPoint_nonneg hν _)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hs x hx y hy
  rw [reading_square]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hr) (sq_nonneg _)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  rcases eq_or_ne (F.card : ℝ) 0 with hz | hz
  · simp [hz]
  field_simp

theorem aligned_reading (Λ F : Finset Site) (a : ℝ) :
    alignedMean betaChi Λ (reading F a) = a / F.card * ∑ x ∈ F, arm betaChi Λ x := by
  have hi (x : Site) : Integrable (fun σ : SpinConfiguration 2 => ⟪(σ x).val,XY.axis.val⟫_ℝ)
      (XY.plusLaw betaChi Λ).toMeasure :=
    ((continuous_spin 2 x).inner continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold alignedMean
  simp_rw [reading, real_inner_comm _ XY.axis.val, real_inner_smul_left, sum_inner]
  rw [integral_const_mul, integral_finsetSum _ fun x _ => hi x]
  rfl

theorem aligned_lower (hν : IsFreeBoundaryState betaChi ν) (c : Site) (hr : 1 ≤ r)
    (hF : F ⊆ move c (box r)) (hn : F.Nonempty) (ha : 0 ≤ a) :
    a * (Real.sqrt (axial ν (8 * r)) / 2) ≤
      alignedMean betaChi (move c (box r)) (reading F a) := by
  rw [aligned_reading]
  have h : (F.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hn)).ne'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum
    (s := F) (fun _ hx => arm_lower hν c hr (hF hx))) (by positivity : 0 ≤ a / (F.card : ℝ)))
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
