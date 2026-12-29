module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Bounded
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # One side of the layer after a dense record

The information between a set above the layer and the layer decreases
when the set is lifted, and it is bounded. One of many equal lifts costs
little. The shifted layer lies on the other side of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement (Centered.translated_cmi)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem missing_mono {J : Finset Site} {o : Site} {r n : ℕ} (h : r ≤ n) :
    missing J o r ⊆ missing J o n := Finset.filter_subset_filter _ fun _ hx =>
  mem_cube.mpr ((mem_cube.mp hx).trans (Nat.cast_le.mpr h))

theorem following (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P Q Q' : Finset Site) :
    Layer.cmi ν J P (Q ∪ Q') = Layer.cmi ν J P Q + Layer.cmi ν (J ∪ Q) P Q' := by
  rw [swap,successive,swap ν J Q,swap ν (J ∪ Q) Q']

theorem opposite (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ᶠ r : ℝ in atTop, ∀ J R X : Finset Site, Flat J →
      ((missing J 0 ⌈N*r⌉₊).card : ℝ) ≤ η * r^2 → (∀ x ∈ R, ‖x‖ ≤ K*r ∧ h*r ≤ x 0) →
        (∀ x ∈ X, ‖x‖ ≤ K*r ∧ (x 0 : ℝ) ≤ -(h*r)) → Layer.cmi ν J R X ≤ ε := by
  let K' := ⌈K/(h/32)⌉₊
  obtain ⟨η,N,hη,hs⟩ := opposite_integer hν (Hole.unit hν) K' hε
  refine ⟨η*(h/32)^2,N*⌈h⌉₊,by positivity,?_⟩
  have ht : Tendsto (fun r : ℝ => ⌊h/16*r⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [ht.eventually hs,(tendsto_id.const_mul_atTop hh).eventually_ge_atTop 32,
    eventually_gt_atTop (0:ℝ)] with r hr h₃₂ h₀
  intro J R X hJ hj hR hX
  have h₁ : (⌊h/16*r⌋₊:ℝ) ≤ h/16*r := Nat.floor_le (by positivity)
  have h₂ : h/32*r ≤ ⌊h/16*r⌋₊ := by
    have := (Nat.lt_floor_add_one (h/16*r)).le
    have h₃ : 32 ≤ h*r := h₃₂
    linarith only [this,h₃]
  have hk : K*r ≤ K'*⌊h/16*r⌋₊ := by
    have h₃ : K ≤ K'*(h/32) := (div_le_iff₀ (show 0 < h/32 by positivity)).mp (Nat.le_ceil _)
    have h₄ := mul_le_mul_of_nonneg_right h₃ h₀.le
    have h₅ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) K')
    linarith only [h₄,h₅]
  refine hr J R X hJ ?_ (fun x hx => ⟨(hR x hx).1.trans hk,by linarith only [(hR x hx).2,h₁]⟩)
    (fun x hx => ⟨(hX x hx).1.trans hk,by linarith only [(hX x hx).2,h₁]⟩)
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (missing_mono ?_))) (hj.trans ?_)
  · refine (Nat.cast_le (α := ℝ)).mp (le_trans ?_ (Nat.le_ceil _))
    push_cast
    have h₃ := mul_le_mul_of_nonneg_right (Nat.le_ceil h) h₀.le
    have h₄ : (⌊h/16*r⌋₊:ℝ) ≤ ⌈h⌉₊*r := by
      have : 0 ≤ h*r := by positivity
      linarith only [h₁,h₃,this]
    exact (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) hη.le

/-- Sites of a cube at height at least g in the direction of the sign. -/
def above (n : ℕ) (σ : ℤ) (g : ℝ) : Finset Site := (box n).filter fun x => g ≤ σ * x 0

theorem mem_above {n : ℕ} {σ : ℤ} {g : ℝ} {x : Site} :
    x ∈ above n σ g ↔ ‖x‖ ≤ n ∧ g ≤ σ * x 0 := by
  rw [above,Finset.mem_filter,mem_box]

/-- Vertical translation by k steps in the direction of the sign. -/
def lift' (σ : ℤ) (k : ℕ) : Site := Pi.single 0 (σ * k)

theorem above_shift {n k : ℕ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {g : ℝ} (hg : 0 ≤ g) :
    above n σ (g + k) ⊆ move (lift' σ k) (above n σ g) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_above.mp hx
  obtain ⟨y,rfl⟩ := (Equiv.addLeft (lift' σ k)).surjective x
  change lift' σ k + y ∈ _
  refine (mem_move _ _).mpr (mem_above.mpr ?_)
  change ‖lift' σ k + y‖ ≤ n at h₁
  change g + k ≤ σ * ((lift' σ k + y) 0 : ℤ) at h₂
  have hz : (lift' σ k + y) 0 = σ*k + y 0 := by simp [lift']
  have hs : (σ:ℝ)*σ = 1 := by rcases hσ with rfl|rfl <;> norm_num
  rw [hz] at h₂
  push_cast at h₂
  have h₃ : (σ:ℝ)*(σ*k + y 0) = k + σ*y 0 := by
    rw [mul_add,← mul_assoc,hs,one_mul]
  rw [h₃] at h₂
  have h₄ : g ≤ σ*y 0 := by linarith only [h₂]
  refine ⟨(pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_,h₄⟩
  have h₅ := (norm_le_pi_norm (lift' σ k + y) i).trans h₁
  rw [Int.norm_eq_abs] at h₅ ⊢
  fin_cases i
  · change |((y 0 : ℤ) : ℝ)| ≤ n
    change |(((lift' σ k + y) 0 : ℤ) : ℝ)| ≤ n at h₅
    rw [hz] at h₅
    push_cast at h₅
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
    rcases hσ with rfl|rfl
    · push_cast at h₄ h₅
      rw [one_mul] at h₄ h₅
      rw [abs_of_nonneg (by linarith only [h₄,hg])]
      linarith only [(abs_le.mp h₅).2,hk]
    push_cast at h₄ h₅
    rw [abs_of_nonpos (by linarith only [h₄,hg])]
    linarith only [(abs_le.mp h₅).1,hk]
  · simpa [lift'] using h₅
  simpa [lift'] using h₅

theorem one_small (f : ℕ → ℝ) {C ε : ℝ} {m : ℕ} (hm : 0 < m) (h₀ : f 0 ≤ C) (h₁ : 0 ≤ f m)
    (hc : C ≤ ε*m) : ∃ j < m, f j ≤ f (j+1) + ε := by
  by_contra! h
  have hs : (∑ j ∈ Finset.range m, ε) < ∑ j ∈ Finset.range m, (f j - f (j+1)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne') fun j hj => by
      linarith only [h j (Finset.mem_range.mp hj)]
  rw [Finset.sum_range_sub',Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  linarith only [hs,h₀,h₁,hc,mul_comm ε m]

theorem move_union (a : Site) (P Q : Finset Site) : move a (P ∪ Q) = move a P ∪ move a Q :=
  Finset.map_union _ _

theorem move_back (a : Site) (P : Finset Site) : move a (move (-a) P) = P := by
  ext x
  obtain ⟨y,rfl⟩ := (Equiv.addLeft a).surjective x
  change a + y ∈ _ ↔ a + y ∈ _
  rw [mem_move]
  have h := mem_move (Λ := P) (-a) (a+y)
  rwa [neg_add_cancel_left] at h

theorem move_mem {a x : Site} {P : Finset Site} : x ∈ move a P ↔ x - a ∈ P := by
  have h := mem_move (Λ := P) a (x-a)
  rwa [add_sub_cancel] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
