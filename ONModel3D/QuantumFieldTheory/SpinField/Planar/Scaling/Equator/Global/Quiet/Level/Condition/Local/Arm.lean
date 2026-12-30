module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Local.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.Linarith

/-! The mean of a spin at the centre of a small cube, for any spins
outside and a weak positive field inside. It exceeds the aligned
magnetization of the cube by at most the field times the box sum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity (exchange)
open StatisticalMechanics.Stiffness (Slab.act Slab.kernel Slab.kernel_nonneg)
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Thermal.Dose (arm)
open Equator.Window (Prediction.frame Prediction.wall Prediction.gap_le)
open Equator.Window.Bridge (Channel hidden hidden_read)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}
    {G : ℕ → ℝ} {x : ↥Λ} {r : ℕ}

private def blank : Channel ↥Λ (Fin 0) := ⟨Fin.elim0,Fin.elim0,Fin.elim0,0,fun _ => by simp⟩

/-- Without field the prediction from outside is at most the aligned one. -/
theorem free_wall (hG : arm betaChi (box r) 0 ≤ G r) (hn : move x.val (box (r+1)) ⊆ Λ)
    {S : Finset ↥Λ} (hS : ∀ y ∈ S, y.val ∉ move x.val (box r)) (ζ : Pattern 2 Λ) (c : Fin 2) :
    |fixedMean (freeGraph betaChi_pos.le Λ) S ζ (coord c x)| ≤ G r := by
  obtain ⟨V,hv,_,he⟩ := Prediction.wall blank S ζ ⟨betaChi_pos.le,le_rfl⟩ hG hn hS c
  have h := he (Y := fun _ => 1) (B := 1) ⟨measurable_const,fun _ => (abs_one).le⟩
    fun _ _ _ => rfl
  simp only [mul_one] at h
  rw [← hidden_read,show (∫ η, coord c x (StatisticalMechanics.LayerBridge.Capacity.splice S η ζ)
    ∂(hidden (freeGraph betaChi_pos.le Λ) S ζ).toMeasure) = _ from h]
  have hb := norm_integral_le_of_norm_le_const (μ := (hidden (freeGraph betaChi_pos.le Λ) S ζ).toMeasure)
    (f := V) (C := G r) (.of_forall fun η => (Real.norm_eq_abs _).trans_le (hv.bound η))
  rwa [Real.norm_eq_abs,probReal_univ,mul_one] at hb

private theorem act_free (o : ↥Λ) {h : ↥Λ → ℝ} (hh : 0 ≤ h)
    (J : ↥(XY.Current.internalBonds Λ) → ℝ) (w : ↥Λ → ℝ) :
    Slab.act (N := 2) 0 (ghost betaChi_pos.le o hh).left (ghost betaChi_pos.le o hh).right
      (Sum.elim J fun _ => 0) w =
    Slab.act 0 (freeGraph betaChi_pos.le Λ).left (freeGraph betaChi_pos.le Λ).right J w := by
  funext σ
  refine congrArg (· + LeeYang.projection w 0 σ) ?_
  rw [exchange,exchange,Fintype.sum_sum_type]
  simp only [Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero,Sum.elim_inl]
  rfl

theorem field_wall (hμ : IsFreeBoundaryState betaChi μ) (hG : arm betaChi (box r) 0 ≤ G r)
    (hn : move x.val (box (r+1)) ⊆ Λ) (o : ↥Λ) (ho : o.val ∉ move x.val (box r))
    {h : ↥Λ → ℝ} (hh : 0 ≤ h) {m : ℝ} (hm : ∀ y : ↥Λ, y.val ∈ move x.val (box r) → h y ≤ m)
    (ζ : Pattern 2 Λ) (c : Fin 2) :
    |fixedMean (ghost betaChi_pos.le o hh) (observedSites Λ (move x.val (box r)))ᶜ ζ (coord c x)| ≤
      G r + m/2 * boxSum μ r := by
  let S := (observedSites Λ (move x.val (box r)))ᶜ
  let g := freeGraph betaChi_pos.le Λ
  have hs (y : ↥Λ) : y ∈ S ↔ y.val ∉ move x.val (box r) := by
    simp only [S,Finset.mem_compl,mem_observedSites]
  have hc : x.val ∈ move x.val (box r) := Prediction.gap_le.mp
    ((Equator.Window.Prediction.gap_self _).le.trans (Nat.zero_le _))
  have hx : x ∉ S := fun hi => (hs x).mp hi hc
  have hos : o ∈ S := (hs o).mpr ho
  let b : ↥Λ → ℝ := fun i => if i ∈ S then 0 else h i
  have hb : 0 ≤ b := fun i => by
    change 0 ≤ if i ∈ S then 0 else h i
    split
    · exact le_rfl
    · exact hh i
  have ht : ∀ z, 0 ≤ twoPoint μ z := NonGaussian.Threshold.twoPoint_nonneg hμ
  refine (coord_le _ ζ hx c).trans ?_
  rw [common_mean _ hx,show inner (ghost betaChi_pos.le o hh) S = Sum.elim (inner g S) fun _ => 0 from
    funext (ghost_inner _ o hh hos),ghost_pull _ o hh hos,act_free]
  refine (increment_le (inner_nonneg g S) (pull_nonneg g S) hb x).trans (add_le_add ?_ ?_)
  · rw [← common_mean g hx]
    exact (le_abs_self _).trans (free_wall hG hn (fun y hy => (hs y).mp hy) _ _)
  have hk (y : ↥Λ) : b y * Slab.kernel (N := 2) 0 1 g.left g.right (inner g S) 0 x y ≤
      if y.val ∈ move x.val (box r) then m/2 * twoPoint μ (y.val-x.val) else 0 := by
    by_cases hy : y ∈ S
    · rw [ite_eq_right ((hs y).mp hy),show b y = 0 from ite_eq_left hy,zero_mul]
    have hy' : y.val ∈ move x.val (box r) := not_not.mp (mt (hs y).mpr hy)
    rw [ite_eq_left hy',show b y = h y from ite_eq_right hy]
    have h₁ := (kernel_bond (u := g.left) (v := g.right) (inner_nonneg g S) (L := g.coupling) (fun e => by
      unfold inner
      split
      · exact g.nonneg e
      · exact le_rfl) x y).trans_eq (kernel_response g x y)
    have h₂ := response_le_twoPoint hμ le_rfl x y
    have h₃ : 0 ≤ m := (hh y).trans (hm y hy')
    calc
      _ ≤ m * (1/2 * twoPoint μ (y.val-x.val)) :=
        mul_le_mul (hm y hy') (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
          (Slab.kernel_nonneg (by decide) (inner_nonneg g S) x y) h₃
      _ = _ := by ring
  refine (Finset.sum_le_sum fun y _ => hk y).trans ?_
  have hm0 : 0 ≤ m := (hh x).trans (hm x hc)
  rw [Finset.sum_coe_sort Λ (fun y => if y ∈ move x.val (box r) then m/2 * twoPoint μ (y-x.val) else 0),
    ← Finset.sum_filter,boxSum,Finset.mul_sum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := move x.val (box r))
    (fun y hy => (Finset.mem_filter.mp hy).2) fun y _ _ =>
      mul_nonneg (by linarith only [hm0]) (ht _)).trans_eq ?_
  rw [move,Finset.sum_map]
  exact Finset.sum_congr rfl fun z _ => by simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
