module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Low
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute size of a private change. The rule of a cell and the change
of a wall are both bounded by sums of shifted copies, so the private
changes form a ladder of their own. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Stress.Fixed.Construction
open Meet
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {A : Type} [Fintype A]

/-- The absolute sum over the letters. -/
def total (V : Ω → A → ℝ) (σ : Ω) : ℝ := ∑ a, |V σ a|

theorem total_nonneg (V : Ω → A → ℝ) (σ : Ω) : 0 ≤ total V σ := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_bounded {X : Ω → ℝ} (hX : IsBoundedObservable X) : IsBoundedObservable fun σ => |X σ| :=
  ⟨hX.1.abs,hX.2.choose,fun σ => by rw [abs_abs]; exact hX.2.choose_spec σ⟩

theorem total_bounded {V : Ω → A → ℝ} (hV : ∀ a, IsBoundedObservable fun σ => V σ a) :
    IsBoundedObservable (total V) := bounded_sum univ fun a _ => abs_bounded (hV a)

theorem total_support {V : Ω → A → ℝ} {S : Set Site} (hV : ∀ a, DependsOn (fun σ => V σ a) S) :
    DependsOn (total V) S := fun _ _ e => sum_congr rfl fun a _ => congrArg abs (hV a e)

theorem total_add (V W : Ω → A → ℝ) (σ : Ω) :
    total (fun σ a => V σ a+W σ a) σ ≤ total V σ+total W σ := by
  rw [total,total,total,← sum_add_distrib]
  exact sum_le_sum fun a _ => abs_add_le _ _

theorem total_wall {V : Ω → A → ℝ} (hV : ∀ a, IsBoundedObservable fun σ => V σ a) (β : ℕ) (σ : Ω) :
    total (fun σ a => fromWall β (fun τ => V τ a) σ) σ ≤ fromWall β (total V) σ := by
  have h : fromWall β (total V) σ = ∑ a, fromWall β (fun τ => |V τ a|) σ :=
    integral_finsetSum _ fun a _ => (abs_bounded (hV a)).integrable _
  rw [h]
  exact sum_le_sum fun a _ => abs_integral_le_integral_abs

variable {m ℓ : ℕ} {K : Channel (width m) A} {U U' : Sensor Ω A} {V : Ω → A → ℝ}

/-- The other letters of the cell and the rule only average. -/
theorem total_outward (hc : Mixing.Interior K) (t : ℕ) (σ : Ω) :
    total (outward U K (fun u => θ (t • u)) V) σ ≤ gather t m (total V) σ := by
  have hcell : ∑ j : ↥K.cell, total V (θ (t • j.val) σ) ≤ gather t m (total V) σ := by
    rw [sum_coe_sort K.cell fun j => total V (θ (t • j) σ)]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => (Terminal.cell hc ⟨j,hj⟩).property)
      fun _ _ _ => total_nonneg _ _
  refine le_trans ?_ hcell
  have h₁ (a : A) : |outward U K (fun u => θ (t • u)) V σ a| ≤ ∑ j : ↥K.cell, ∑ y : ↥K.cell → A,
      ((∏ k ∈ univ.erase j, (U.read σ k.val).mass (y k))*|V (θ (t • j.val) σ) (y j)|)*
        (K.rule y).mass a := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
    rw [abs_mul,abs_mul,abs_of_pos ((K.rule y).positive a),abs_of_nonneg
      (prod_nonneg fun k _ => ((U.read σ k.val).positive (y k)).le)]
  refine (sum_le_sum fun a _ => h₁ a).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  simp only [← mul_sum,(K.rule _).total,mul_one]
  have h₂ : ∑ y : ↥K.cell → A, (∏ k ∈ univ.erase j, (U.read σ k.val).mass (y k))*
      |V (θ (t • j.val) σ) (y j)| = ∑ y : ↥K.cell → A, ∏ k,
        (if k = j then |V (θ (t • j.val) σ) (y k)| else (U.read σ k.val).mass (y k)) := by
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ j),ite_eq_left rfl,mul_comm]
    exact congrArg (_*·) (prod_congr rfl fun k hk => (ite_eq_right (mem_erase.mp hk).1).symm)
  rw [h₂,← Fintype.prod_sum fun (k : ↥K.cell) (a : A) =>
    if k = j then |V (θ (t • j.val) σ) a| else (U.read σ k.val).mass a]
  rw [← mul_prod_erase univ _ (mem_univ j)]
  have h₃ : ∏ k ∈ univ.erase j, ∑ a, (if k = j then |V (θ (t • j.val) σ) a| else
      (U.read σ k.val).mass a) = 1 := prod_eq_one fun k hk => by
    simp only [ite_eq_right (mem_erase.mp hk).1]
    exact (U.read σ k.val).total
  rw [h₃,mul_one]
  simp only [↓reduceIte]
  exact le_rfl

theorem grid_card {t m : ℕ} (ht : 0 < t) : (grid t m).card = (box m).card := by
  refine card_image_of_injective _ fun e e' h => ?_
  funext k
  have := congrFun h k
  simp only [Pi.smul_apply,nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast ht.ne') this

/-- The change caused by the new walls. -/
theorem total_change (c : Law A) {t u' : ℕ} (ht : 0 < t) (X : Ω → ℝ) (σ : Ω) :
    total (spreadChange U' c ℓ u' (grid t m) X) σ ≤
      2*gather t m (fun τ => |X τ-fromWall u' X τ|) σ := by
  have hN : (1:ℝ) ≤ (grid t m).card := by
    have : (grid t m).Nonempty := ⟨t • 0,mem_image_of_mem _ (by simp [box])⟩
    exact_mod_cast this.card_pos
  have hweight : ∑ a, |(U'.read σ 0).mass a-c.mass a| ≤ 2 := by
    refine (sum_le_sum fun a _ => (abs_sub _ _).trans (add_le_add
      (abs_of_pos ((U'.read σ 0).positive a)).le (abs_of_pos (c.positive a)).le)).trans_eq ?_
    rw [sum_add_distrib,(U'.read σ 0).total,c.total]
    norm_num
  have hone (v : Site) : ∑ a, |shiftChange U' c ℓ u' X v σ a| ≤
      2*|X (θ v σ)-fromWall u' X (θ v σ)| := by
    unfold shiftChange
    split_ifs
    · simp only [abs_mul,← sum_mul]
      exact mul_le_mul_of_nonneg_right hweight (abs_nonneg _)
    · simp only [abs_zero,sum_const_zero]
      positivity
  calc
    _ ≤ ∑ a, ∑ v ∈ grid t m, |shiftChange U' c ℓ u' X v σ a| := by
      refine sum_le_sum fun a _ => ?_
      rw [spreadChange,abs_mul,abs_of_nonneg (by positivity)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hN)).trans
        (abs_sum_le_sum_abs _ _)
    _ = ∑ v ∈ grid t m, ∑ a, |shiftChange U' c ℓ u' X v σ a| := sum_comm
    _ ≤ ∑ v ∈ grid t m, 2*|X (θ v σ)-fromWall u' X (θ v σ)| := sum_le_sum fun v _ => hone v
    _ = _ := by
      have h := spread_grid (m := m) ht (fun τ => 2*|X τ-fromWall u' X τ|) σ
      rw [spread,grid_card ht] at h
      have hb : ((box m).card:ℝ) ≠ 0 := by
        rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
        have := width_pos m
        positivity
      have h₁ := mul_left_cancel₀ (inv_ne_zero hb) h
      rw [h₁]
      unfold gather
      rw [mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
