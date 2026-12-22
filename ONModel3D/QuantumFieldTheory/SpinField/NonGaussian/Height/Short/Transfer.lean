module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Margin

/-! Transfer time spent in the forward translate to the ordinary row after a successful prefix. Its cost is the exact cube of the child to parent ratio times a constant independent of the number of levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open Filter MeasureTheory Budget Bridge Threshold Crossing
open Bridge.Prediction (region mem_region region_mono observedSites mem_observedSites)
open Relative (points block block_dist)
open Relative.Probe (points_in points_card lifted_points frame frame_inside frame_outside)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {s : Segment} {x y z : Site} {n i j N L D : ℕ}
    {a b w : ↥Λ} {q : ↥Λ → ℝ} {T Y : Finset ↥Λ}
    {K A η δ ρ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open Height.Local
variable {e : Axis} {B M : ℕ}
open Relative (duration duration_pos)
open NearLeg (width width_pos)
variable {p : ↥Λ → ℝ} {k₀ : ℕ} {C : ℝ}

def portion (C : ℝ) (k₀ : ℕ) := C / ((2:ℝ)^k₀)^3

theorem portion_pos (hC : 0 < C) (k₀ : ℕ) : 0 < portion C k₀ := by
  unfold portion
  positivity

theorem portion_le (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hs : s.u+k₀ = s.v) (ρ : ℝ) (T : Finset ↥Λ) (a : ↥Λ) :
    C * (groupOf Subtype.val s T a).card * width ν ρ s.v ≤
      portion C k₀ * duration ν ρ s.v := by
  have hw := width_pos hν ρ s.v
  have hh : ((groupOf Subtype.val s T a).card:ℝ) ≤ ((2:ℝ)^s.u)^3 := by
    exact_mod_cast group_volume a T s
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) hw.le).trans_eq ?_
  rw [portion,duration,← hs,pow_add]
  field_simp

def Exchange (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C : ℝ) (j : ℕ) :=
  ∀ {Λ : Finset Site} {q p : ↥Λ → ℝ} {T : Finset ↥Λ} {x : Site} {s : Segment}
    {M k₀ : ℕ} {e : Axis}, 9 ≤ M → Intact q x (M*2^s.v) →
    points T = block (corner s.v x) s.v → s.u+k₀ = s.v → j ≤ s.v →
    0 ≤ p → p ≤ q → (∀ z : ↥Λ, ahead e s.v x z.val → p z = q z) →
    ∀ (i a : ↥Λ), Trial.markMass (freeGraph betaChi_pos.le Λ) p a (groupOf Subtype.val s T i)
      (marks Λ e s.v x) / duration ν ρ s.v ≤
        portion C k₀ * ∑ y ∈ marks Λ e s.v x, response (freeGraph betaChi_pos.le Λ) p a y

theorem exchange (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ (j : ℕ) (C : ℝ), 0 < C ∧ Exchange ν ρ C j := by
  obtain ⟨H,hH⟩ := Prediction.shrink hν
  obtain ⟨u,hu⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1:ℕ) < 2)).eventually_ge_atTop (16*H)).exists
  obtain ⟨Z,hZ,h⟩ := Relative.partition_bound hν hρ hρ' hH u
  refine ⟨u,Z,hZ,?_⟩
  intro V r r' A b t m n f hM hi ht hlen hj hp hq hc i a
  have hv := (hi.mono (Nat.mul_le_mul_right _ (show 8 ≤ m by omega))).inside
  have he := h hi.origin hp (hq.trans hi.upper) hj (marks_eq (e := f) hv)
    (unchanged hi hM hu hj hc) (T := groupOf Subtype.val t A i)
    (fun _ hx _ hy => outside ht hx hy) a
  rw [div_le_iff₀ (duration_pos hν _ _),mul_right_comm]
  exact he.trans (mul_le_mul_of_nonneg_right (portion_le hν hZ hlen ρ A i)
    (Finset.sum_nonneg fun _ _ => response_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
