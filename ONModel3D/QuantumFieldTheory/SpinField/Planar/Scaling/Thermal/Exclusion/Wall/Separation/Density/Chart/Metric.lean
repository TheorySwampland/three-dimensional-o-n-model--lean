module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Rectangles
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The endpoints converge after multiplying by the mesh. Use the same integer
divisions for the moving gap and the finite patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open scoped Topology
open Recovery.Block
open Recovery.Cell
open Recovery.Block.Unit (Moving)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {q L : ℕ}

def domain (q L : ℕ) (i : Tile) : Set (Point 2) :=
  Placement.inside (fun j => low (q:ℝ)⁻¹ ((q*L:ℝ)⁻¹) (i.val j))
    (fun j => high (q:ℝ)⁻¹ ((q*L:ℝ)⁻¹) (i.val j))

theorem limits (h : Realizes ν S p u Q) (hq : 0 < q) :
    Tendsto (fun m => (Window.mesh h m).val * ((u m / q : ℕ):ℝ)) atTop (𝓝 (q:ℝ)⁻¹) := by
  have hp : 0 < (q:ℝ) := by positivity
  have h₁ : Tendsto (fun m => ((u m / q : ℕ):ℝ) / (u m:ℝ)) atTop (𝓝 (q:ℝ)⁻¹) := by
    simpa only [Function.comp_def,inv_mul_eq_div,Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (inv_pos.mpr hp).le).comp
        (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop)
  simpa only [Window.mesh,reciprocal,div_eq_mul_inv,mul_comm] using h₁

theorem widths (h : Realizes ν S p u Q) (hq : 0 < q) (hL : 0 < L) :
    Tendsto (fun m => (Window.mesh h m).val * ((u m / q / L : ℕ):ℝ))
      atTop (𝓝 (q*L:ℝ)⁻¹) := by
  simpa only [Nat.div_div_eq_div_mul,Nat.cast_mul] using limits h (mul_pos hq hL)

theorem metric (hq : 0 < q) (hL : 32 ≤ L) :
    0 < (q*L:ℝ)⁻¹ ∧ 2*(q*L:ℝ)⁻¹ < (q:ℝ)⁻¹ := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hL' : 2 < (L:ℝ) := by exact_mod_cast (show 2 < L by omega)
  have hl := zero_lt_two.trans hL'
  exact ⟨by positivity,by field_simp; exact hL'⟩

theorem physical (hq : 0 < q) (hL : 32 ≤ L) (i : Tile) : domain q L i ⊆ exterior q := by
  intro x hx
  obtain ⟨k,hk⟩ := i.property
  obtain ⟨hl,hu⟩ := hx k
  have hp := (metric hq hL).1
  have hq' : 0 < (q:ℝ) := by positivity
  refine ⟨k,?_⟩
  rw [← div_lt_iff₀' hq',div_eq_mul_inv]
  rcases (by omega : i.val k = 0 ∨ i.val k = 2) with hi|hi
  · simp only [high,hi,↓reduceIte] at hu
    linarith only [hu,hp,neg_le_abs (x k),inv_pos.mpr hq']
  simp only [low,hi,↓reduceIte,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] at hl
  linarith only [hl,hp,le_abs_self (x k),inv_pos.mpr hq']

theorem moving (h : Realizes ν S p u Q) (hq : 0 < q) (hL : 32 ≤ L) (i : Tile) :
    Moving (domain q L i) (Window.mesh h) (fun m => patch ((u m/q:ℕ):ℤ) ((u m/q/L:ℕ):ℤ) i) := by
  let e := fun m => corners ((u m/q:ℕ):ℤ) ((u m/q/L:ℕ):ℤ) i
  refine ⟨fun j => low (q:ℝ)⁻¹ (q*L:ℝ)⁻¹ (i.val j),
    fun j => high (q:ℝ)⁻¹ (q*L:ℝ)⁻¹ (i.val j),e,?_,?_,?_,.inl ⟨rfl,.of_forall fun _ => rfl⟩⟩
  · intro j
    have hh := metric hq hL
    dsimp only
    generalize i.val j = a
    fin_cases a <;> norm_num [low,high] at hh ⊢ <;> linarith only [hh.1,hh.2]
  · apply tendsto_pi_nhds.mpr
    intro j
    have hx := limits h hq
    have hy := widths (L := L) h hq (by omega)
    simp only [Recovery.location,e,corners,low]
    split_ifs <;>
      simp only [Int.cast_neg,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
      mul_neg,mul_add,mul_sub,mul_left_comm _ (4:ℝ),mul_left_comm _ (3:ℝ)]
    · exact ((hx.const_mul 4).add hy).neg
    · exact ((hx.const_mul 3).sub (hy.const_mul 3)).neg
    exact (hx.const_mul 3).add (hy.const_mul 3)
  apply tendsto_pi_nhds.mpr
  intro j
  have hx := limits h hq
  have hy := widths (L := L) h hq (by omega)
  simp only [Recovery.location,e,corners,high]
  split_ifs <;>
    simp only [Int.cast_neg,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
      mul_neg,mul_add,mul_sub,mul_left_comm _ (4:ℝ),mul_left_comm _ (3:ℝ)]
  · exact ((hx.const_mul 3).add (hy.const_mul 3)).neg
  · exact (hx.const_mul 3).sub (hy.const_mul 3)
  exact (hx.const_mul 4).add hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
