module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Meet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Dense records separate opposite bounded sets at real scales.
A uniform information bound also holds between a bounded displaced
set and the entire plane layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Arm.Opening.Guard (Flat missing)

open Equator.Arm.Opening.Guard (mem_cube coordinate_le)
open scoped Classical

open Equator.Arm.Opening.Guard (missing_mono)

theorem following (β : Band) (J P Q Q' : Finset Site) :
    information β J P (Q ∪ Q') = information β J P Q + information β (J ∪ Q) P Q' := by
  rw [swap,successive,swap β J Q,swap β (J ∪ Q) Q']

theorem opposite (hU : Sheet.Screen.Uniform) (ha : Across) (K : ℝ) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ Eventual fun β r => ∀ J R X : Finset Site, Flat J →
      ((missing J 0 ⌈N*r⌉₊).card : ℝ) ≤ η * r^2 → (∀ x ∈ R, ‖x‖ ≤ K*r ∧ h*r ≤ x 0) →
        (∀ x ∈ X, ‖x‖ ≤ K*r ∧ (x 0 : ℝ) ≤ -(h*r)) → information β J R X ≤ ε := by
  let K' := ⌈K/(h/32)⌉₊
  obtain ⟨η,N,hη,δ,hδ,hs⟩ := opposite_integer hU ha K' hε
  refine ⟨η*(h/32)^2,N*⌈h⌉₊,by positivity,δ/(h/16),by positivity,?_⟩
  have ht : Tendsto (fun r : ℝ => ⌊h/16*r⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [ht.eventually hs,(tendsto_id.const_mul_atTop hh).eventually_ge_atTop 32,
    eventually_gt_atTop (0:ℝ)] with r hr h₃₂ h₀
  intro β hmass J R X hJ hj hR hX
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
  have hme : (⌊h/16*r⌋₊:ℝ)*Thermal.m β ≤ δ := by
    refine (mul_le_mul_of_nonneg_right h₁ (m_nonneg (Length.in_band β.property))).trans ?_
    rw [mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < h/16)).mp hmass
  refine hr β hme J R X hJ ?_ (fun x hx => ⟨(hR x hx).1.trans hk,by linarith only [(hR x hx).2,h₁]⟩)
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

theorem halves (β : Band) {J : Finset Site} {F U A B : Finset Site} {a : ℝ}
    (hJ : J ⊆ F) (hU : U ⊆ F) (hF : Flat F) (hA : ∀ x ∈ A, (0:ℝ) < x 0) (hB : ∀ x ∈ B, (x 0:ℝ) < 0)
    (h₁ : information β J A F ≤ a) (h₂ : information β J B F ≤ a) (h₃ : information β F A B ≤ a) :
    information β J U (A ∪ B) ≤ 3*a := by
  have flat₀ : ∀ x ∈ F, (x 0:ℝ) = 0 := fun x hx => by rw [hF x hx,Int.cast_zero]
  have hFA : Disjoint F A := Finset.disjoint_left.mpr fun x hx hy => (hA x hy).ne' (flat₀ x hx)
  have hFB : Disjoint F B := Finset.disjoint_left.mpr fun x hx hy => (hB x hy).ne (flat₀ x hx)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy => (hA x hx).not_gt (hB x hy)
  have h₄ := widen (J := J) β hU (Finset.Subset.refl (A ∪ B)) (Finset.disjoint_union_right.mpr ⟨hFA,hFB⟩)
  have h₅ := successive β J A F B
  have h₆ := successive β J F A B
  rw [Finset.union_comm F A,Finset.union_eq_right.mpr hJ] at h₆
  have h₇ := cmi_nonneg (J := J) β hAB
  rw [following β J F A B] at h₄
  rw [swap] at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem total (hblock : Sheet.Block) (K : ℝ) {h : ℝ} (hK : 0 < K)
    (hh : 0 < h) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ (β : Band) (P S : Finset Site), Flat P →
      (∀ x ∈ S, ‖x‖ ≤ K*r ∧ h*r ≤ |(x 0 : ℝ)|) → information β ∅ S P ≤ C := by
  obtain ⟨C₁,hC₁,h₁⟩ := planar_bound hblock (K := 3*K) hh
  obtain ⟨C₂,hC₂,h₂⟩ := ball_bound hblock hK
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [h₁,h₂] with r h₁ h₂
  intro β P S hP hS
  let A := P.filter fun x => ‖x‖ ≤ 3*K*r
  let B := P.filter fun x => ¬ ‖x‖ ≤ 3*K*r
  have hA : Flat A := fun x hx => hP x (Finset.mem_filter.mp hx).1
  have he : P = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  rw [he,following,Finset.empty_union]
  refine add_le_add ?_ ?_
  · rw [swap]
    refine h₁ β ∅ A S (by simp [Flat]) hA (fun x hx => (Finset.mem_filter.mp hx).2) fun x hx y hy => ?_
    have h := coordinate_le x y 0
    rw [hA x hx,Int.cast_zero,zero_sub,abs_neg] at h
    exact (hS y hy).2.trans h
  exact h₂ β A S B hA (fun x hx => (hS x hx).1) fun y hy =>
    (not_le.mp (Finset.mem_filter.mp hy).2).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
