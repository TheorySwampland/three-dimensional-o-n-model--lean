module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Entry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The readings of two adjacent nets by separated outer words differ by a
summable amount in the index of the net fraction. The bound holds for all
laws of the family and for every word of a given number of points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Contact (innerRadius)
open Stress (position)
open Read (Apart entry_bound prediction_state)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {U q γ ρ η c C : ℝ}

/-- The tensor of the scalar readings of one net. -/
def cell (b : Length.Band) (n : ℕ) (h : ℝ) : Table :=
  fun i t σ => Grid.tensor (d.scalar b n h) σ i t

theorem step_cell (b : Length.Band) (a : Spacing) (j : ℕ) :
    d.step b a j = d.cell b (level a j) (fraction j) := rfl

/-- One summand of the series over the levels. -/
def loss (U q γ ρ : ℝ) (j : ℕ) : ℝ :=
  64 * U * (20000/ρ)^(3+γ) * ((2*fraction (j+1))^γ * d.trim (j+1)^(q+3+γ))

theorem loss_nonneg (hU : 0 ≤ U) (hρ : 0 < ρ) (j : ℕ) : 0 ≤ d.loss U q γ ρ j := by
  have := d.trim_one (j+1)
  have := fraction_pos (j+1)
  unfold loss
  positivity

theorem loss_summable (hγ : 0 < γ) : Summable (d.loss U q γ ρ) := by
  have hs : Summable fun j : ℕ => fraction j ^ (γ/2) := by
    have h := summable_error (δ := 2*γ) (by positivity) 0
    simpa only [zero_add,one_mul,show 2*γ/4 = γ/2 by ring] using h
  have hs' := (summable_nat_add_iff 1).mpr hs
  refine Summable.mul_left _ ?_
  have ht : Summable fun j : ℕ => (2:ℝ)^γ * fraction (j+1) ^ (γ/2) := hs'.mul_left _
  have hsuc : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  refine Summable.of_norm_bounded_eventually_nat ht ?_
  filter_upwards [hsuc.eventually (Mesh.absorb_depth fraction_bound hγ d.A (q+3+γ))] with j hj
  have h₁ := d.trim_one (j+1)
  have h₂ := fraction_pos (j+1)
  rw [Real.norm_of_nonneg (by positivity),Real.mul_rpow (by norm_num) h₂.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

private theorem depth_anti (hA : 0 ≤ d.A) {t v : ℝ} (ht : 0 < t) (htv : t ≤ v) (hv : v ≤ 1) :
    Mesh.depth d.A v ≤ Mesh.depth d.A t := by
  have h₀ : 0 < v := ht.trans_le htv
  refine Real.rpow_le_rpow (add_nonneg zero_le_one
    (Real.log_nonneg ((one_le_div h₀).mpr hv))) (add_le_add le_rfl ?_) hA
  exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht htv)

/-- The numerical form of the change bounds at a wall in fixed units. -/
theorem change_numbers {a : Spacing} {j n m L : ℕ} {s : ℕ → ℝ} (hs : Adjacent s n m)
    (hj : s n = fraction j) (hn : meshRadius a ≤ n) (hn' : n ≤ 2 * meshRadius a)
    (ha : a.val ≤ 1) (hρ : 0 < ρ)
    (hbig : 1 ≤ a.val⁻¹ * (fraction j * d.trim (j+1))) (hL : ρ * a.val⁻¹ ≤ 2 * L)
    (hU : 0 ≤ U) (hq : 0 ≤ q) (hγ : 0 < γ) (hsmall : 40000 * (fraction j * d.trim (j+1)) ≤ ρ) :
    2 * d.breadth s m ≤ L ∧
      U * ((Mesh.length s m)⁻¹ ^ 3 * Mesh.depth d.A (s m)^q) * ((d.breadth s m:ℝ)/L)^(3+γ) ≤
        a.val^3 * d.loss U q γ ρ j := by
  let f := fraction j
  let T := d.trim (j+1)
  have hf : 0 < f := fraction_pos j
  have hT : 1 ≤ T := d.trim_one _
  have ha₀ : 0 < a.val := a.property
  have hsm : f/2 ≤ s m := by
    have := hs.close
    rw [hj] at this
    change f/2 ≤ _
    linarith
  have hdep : Mesh.depth d.A (s m) ≤ T := by
    refine depth_anti d d.hA (fraction_pos _) ?_ (hs.decrease.trans hs.coarse)
    rw [fraction_succ]
    exact hsm
  have hdep₁ := Mesh.depth_one d.hA hs.fine (hs.decrease.trans hs.coarse)
  have hm : (m:ℝ) ≤ 4 * a.val⁻¹ := by
    have h₁ : m ≤ 4 * meshRadius a := by have := hs.twice; omega
    have h₂ : (meshRadius a : ℝ) ≤ a.val⁻¹ := by
      rw [meshRadius_eq_floor ha]
      exact Nat.floor_le (inv_nonneg.mpr ha₀.le)
    have h₃ : (m:ℝ) ≤ 4 * (meshRadius a : ℝ) := by exact_mod_cast h₁
    linarith
  have hlen₀ : 0 < Mesh.length s m :=
    mul_pos (Nat.cast_pos.mpr (hs.positive.trans_le hs.le)) hs.fine
  have hlen : Mesh.length s m ≤ 4 * a.val⁻¹ * f := by
    refine mul_le_mul hm ?_ hs.fine.le (by positivity)
    exact hs.decrease.trans_eq hj
  have hE : (d.breadth s m : ℝ) ≤ 5000 * (a.val⁻¹ * (f*T)) := by
    have h₁ : (d.breadth s m : ℝ) =
        6 * (⌈204 * Mesh.length s m * Mesh.depth d.A (s m)⌉₊ : ℝ) := by
      rw [breadth,Nat.cast_mul]
      rfl
    have h₂ := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 204 * Mesh.length s m * Mesh.depth d.A (s m))).le
    have h₃ : 204 * Mesh.length s m * Mesh.depth d.A (s m) ≤ 204 * (4*a.val⁻¹*f) * T :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlen (by norm_num)) hdep (by linarith) (by positivity)
    change 1 ≤ a.val⁻¹ * (f*T) at hbig
    rw [h₁]
    nlinarith only [h₂,h₃,hbig]
  have hL₀ : 0 < (L:ℝ) := by
    have : 0 < ρ * a.val⁻¹ := by positivity
    linarith
  have hratio : (d.breadth s m : ℝ)/L ≤ 20000/ρ * (f*T) := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hL₀ hρ]
    have h₁ := mul_le_mul_of_nonneg_right hE hρ.le
    have h₂ := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 5000 * (f*T))
    have h₃ : 0 ≤ f*T*L := by positivity
    linarith only [h₁,h₂,h₃]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hsmall (inv_nonneg.mpr ha₀.le)
    have : (2:ℝ) * d.breadth s m ≤ L := by
      change 40000 * (f*T) * a.val⁻¹ ≤ ρ * a.val⁻¹ at h₁
      nlinarith only [h₁,hE,hL]
    exact_mod_cast this
  have hinv : (Mesh.length s m)⁻¹ ≤ 4 * a.val * f⁻¹ := by
    have h₁ : (meshRadius a : ℝ) * f ≤ 2 * Mesh.length s m := by
      refine le_trans ?_ hs.length_left
      rw [Mesh.length,hj]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hf.le
    have h₂ : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
    have h₃ : (Mesh.length s m)⁻¹ ≤ 2 * ((meshRadius a : ℝ) * f)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ hlen₀]
      linarith only [h₁]
    refine h₃.trans ?_
    rw [mul_inv]
    have h₄ := mul_le_mul_of_nonneg_right (inv_meshRadius_le a) (inv_nonneg.mpr hf.le)
    linarith only [h₄]
  have h₁ : (Mesh.length s m)⁻¹ ^ 3 * Mesh.depth d.A (s m)^q ≤ (4*a.val*f⁻¹)^3 * T^q :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hinv 3)
      (Real.rpow_le_rpow (by linarith) hdep hq) (by positivity) (by positivity)
  have h₂ : ((d.breadth s m:ℝ)/L)^(3+γ) ≤ (20000/ρ * (f*T))^(3+γ) :=
    Real.rpow_le_rpow (by positivity) hratio (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hU) h₂ (by positivity)
      (by positivity)).trans_eq ?_
  have hf₂ : 2 * fraction (j+1) = f := by rw [fraction_succ]; change 2*(f/2) = f; ring
  have hp₁ : f^(3+γ) = f^3 * f^γ := by
    rw [Real.rpow_add hf]
    norm_cast
  have hp₂ : T^(q+3+γ) = T^q * T^(3+γ) := by
    rw [show q+3+γ = q+(3+γ) by ring,Real.rpow_add (by linarith)]
  unfold loss
  rw [hf₂]
  change _ = a.val^3 * (64*U*(20000/ρ)^(3+γ) * (f^γ * T^(q+3+γ)))
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hf.le (by linarith),hp₁,hp₂]
  have hc : f⁻¹^3 * f^3 = 1 := by rw [← mul_pow,inv_mul_cancel₀ hf.ne',one_pow]
  calc
    _ = a.val^3 * (64*U*(20000/ρ)^(3+γ) * (f^γ * (T^q * T^(3+γ)))) * (f⁻¹^3 * f^3) := by ring
    _ = _ := by rw [hc,mul_one]

theorem entry_sub (b : Length.Band) (z : Spacing) {V W : SpinConfiguration 2 → ℝ}
    (hv : Continuous V) (hw : Continuous W) {N : ℕ} (l : Fin N → Fin 2) (w : Fin N → Site) :
    entry b z V l w - entry b z W l w = entry b z (V - W) l w := by
  have hp := Read.word_continuous l w
  have h₁ : Integrable (fun σ => V σ * ∏ k, (σ (w k)).val (l k)) (XY.freeState b).toMeasure :=
    (hv.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun σ => W σ * ∏ k, (σ (w k)).val (l k)) (XY.freeState b).toMeasure :=
    (hw.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (mul_sub _ _ _).symm.trans (congrArg (z.val^N * ·) ?_)
  exact (integral_sub h₁ h₂).symm.trans
    (integral_congr_ae (.of_forall fun σ => (sub_mul _ _ _).symm))

theorem cell_local (b : Length.Band) {n : ℕ} {h : ℝ} (hn : 0 < n) (hh : 0 < h) (hh' : h ≤ 1)
    (i t : Fin 3) : Contact.ScalarTest (box (Grid.Net.reach (n*h) (Mesh.depth d.A h)))
      (d.cell b n h i t) :=
  tensor_test (fun p => d.scalar_local b hn hh hh' p) i t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
