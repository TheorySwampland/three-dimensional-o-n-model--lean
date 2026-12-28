module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import Mathlib.Tactic.FinCases

/-! Uniformity in the width of the distant preparation follows from
free predictions of its local differences. Only a two-box estimate at
the chosen physical scale is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Stress.Fixed.Construction (Apart cubeWall boxWord prediction_wall)
open Stress.Fixed.Construction.WallGate (wall_bound cost_inner)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open StatisticalMechanics.PhaseDiagram
variable {y : ℝ}

theorem two (ht : Current.BoundedTwist) :
    ∃ B > (0 : ℝ), ∀ {k : ℕ} {x : Site} {F Z : Observable},
      2 ≤ k → 16 * (k : ℝ) < ‖x‖ → UnitWall k F → IsBoundedObservable Z →
      DependsOn Z (box k : Set Site) →
      |∫ σ, F σ * Z (shift x σ) ∂vacuum| ≤ B * prediction Z k := by
  obtain ⟨B,hB,h⟩ := cost_inner ht
  refine ⟨B ^ 2,by positivity,?_⟩
  intro k x F Z hk hx hf hz hd
  let p : Fin 2 → Site := ![0,x]
  let X : Fin 2 → Observable := ![F,Z]
  have hp : Apart p k := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [p] using hx
    · simpa [p] using hx
    · exact (hij rfl).elim
  have hm (i : Fin 2) : IsBoundedObservable (X i) := by
    fin_cases i
    · exact hf.1
    · exact hz
  have hl (i : Fin 2) : DependsOn (X i) (box k : Set Site) := by
    fin_cases i
    · exact hf.2.1.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    · exact hd
  have hk' : 0 < k := by omega
  have hu := (wall_bound free_at_chi hB hk' (h k hk) hp).estimate free_at_chi hk' hp hm hl
  have hn : 0 ≤ prediction Z k := by
    rw [prediction_wall hz.1]
    exact integral_nonneg fun _ => abs_nonneg _
  have hword : boxWord p X = fun σ => F σ * Z (shift x σ) := by
    funext σ
    rw [boxWord,Fin.prod_univ_two]
    have he : shift (N := 2) 0 σ = σ := by funext a; simp [shift]
    change F (shift 0 σ) * Z (shift x σ) = _
    rw [he]
  rw [hword,Fin.prod_univ_two] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hn ((wall_prediction hf.1 hf.2.1).trans_le hf.2.2)) (sq_nonneg _))

/-- The width change is translated back to the origin before computing
its free prediction. This comparison is only made at fixed y. -/
def Change (U W : Wall.Observable) (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (x : Site) (Z : Observable), 16 * (k : ℝ) < ‖x‖ ∧ IsBoundedObservable Z ∧
    DependsOn Z (box k : Set Site) ∧ (∀ σ, U σ - W σ = Z (shift x σ)) ∧ prediction Z k ≤ δ

theorem change_bound (ht : Current.BoundedTwist) (hy : 0 < y) (d : ℝ) :
    ∃ B > (0 : ℝ), ∀ {k : ℕ} {δ : ℝ} {U W : Wall.Observable} {F : Observable},
      2 ≤ k → Change U W k δ → UnitWall k F →
      |y ^ (2 * d) * (∫ σ, F σ * U σ ∂vacuum) -
       y ^ (2 * d) * (∫ σ, F σ * W σ ∂vacuum)| ≤ B * δ := by
  obtain ⟨B,hB,h⟩ := two ht
  have hp := Real.rpow_pos_of_pos hy (2 * d)
  refine ⟨y ^ (2 * d) * B,mul_pos hp hB,?_⟩
  intro k δ U W F hk hw hf
  obtain ⟨x,Z,hx,hz,hd,he,hu⟩ := hw
  have hi (V : Wall.Observable) : Integrable (fun σ => F σ * V σ) vacuum :=
    (hf.1.mul (.of_continuous V.continuous)).integrable (XY.freeState betaChi)
  rw [← mul_sub,← integral_sub (hi U) (hi W),abs_mul,abs_of_pos hp,mul_assoc]
  simp_rw [← mul_sub,he]
  exact mul_le_mul_of_nonneg_left ((h hk hx hf hz hd).trans
    (mul_le_mul_of_nonneg_left hu hB.le)) hp.le

theorem stable_of_change (ht : Current.BoundedTwist) (hn : Tendsto N l atTop) (hs : 0 < s)
    (hy : 0 < y) (d : ℝ)
    (h : ∀ δ > (0 : ℝ), ∀ᶠ ε in m, ∀ᶠ ε' in m, ∀ᶠ j in l,
      Change (V y ε j) (V y ε' j) ⌊s * N j⌋₊ δ) :
    Stable l m N V d s y := by
  obtain ⟨B,hB,hu⟩ := change_bound ht hy d
  have hk := (tendsto_nat_floor_mul_atTop _ hs).comp hn
  intro δ hδ
  filter_upwards [h (δ / B) (by positivity)] with ε hε
  filter_upwards [hε] with ε' hε'
  filter_upwards [hε',hk.eventually (eventually_ge_atTop 2)] with j hj hj' F hf
  exact (hu hj' hj hf).trans_eq (mul_div_cancel₀ _ hB.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
