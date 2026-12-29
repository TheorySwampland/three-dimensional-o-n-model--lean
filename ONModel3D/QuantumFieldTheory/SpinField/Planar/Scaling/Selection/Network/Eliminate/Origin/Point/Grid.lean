module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Riemann
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! A signed bounded lattice observable can be kept inside the exact
grid expansion of a compactly supported magnetic word. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Grid

open Critical Filter MeasureTheory Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.ContactGrid
open Stress.Multiple.Expansion.Window (Block)
open Recovery.Strong.Mesh (field)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private theorem field_component {S : LatticeFamily} (hS : IsRawField S)
    (z : Spacing → Spacing) {b : Spacing} (i : Fin 2)
    {g : RealTest} {D : Finset Site} (hg : ∀ y ∉ D, g (position b y) = 0) (σ : Ω) :
    field S z b σ (componentTest i g) =
      ∑ y ∈ D, b.val ^ 3 * (g (position b y) * ((z b).val * (σ y).val i)) := by
  have hD (y : Site) (hy : y ∉ D) : componentTest (N := 2) i g (position b y) = 0 := by
    change g (position b y) • EuclideanSpace.single i (1 : ℝ) = 0
    rw [hg y hy, zero_smul]
  have hj (j : Fin 2) (y : Site) :
      componentTest (N := 2) i g (position b y) j = if j = i then g (position b y) else 0 := by
    change projectTest (N := 2) j (componentTest (N := 2) i g) (position b y) = _
    rw [project_component (N := 2) j i g]
    by_cases he : j = i <;> simp [he]
  change (z b).val * S b σ (componentTest i g) = _
  rw [raw_evaluation hS z hD, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun y _ => by simp [hj, mul_assoc]
  · intro j _ hji
    simp [hj, hji]
  · simp

theorem sample {S : LatticeFamily} {k : ℕ} {X : Observable} {f : Fin k → RealTest}
    (hS : IsRawField S) (ν : ProbabilityMeasure Ω) (hX : IsBoundedObservable X)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin k → Fin 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    (∫ σ, X σ * (Block.mk k l f).value (field S z b σ) ∂ν.toMeasure) =
      gridSum b (magneticWeight f) (fun y => ∫ σ, X σ * spinWord z b l y σ ∂ν.toMeasure) := by
  classical
  let D := fun i => (finite_position_support b (hf i)).toFinset
  let W (y : Fin k → Site) := b.val ^ (3 * k) * magneticWeight f (position b ∘ y)
  have hD (i : Fin k) (y : Site) (hy : y ∉ D i) : f i (position b y) = 0 := by
    by_contra hn
    exact hy ((finite_position_support b (hf i)).mem_toFinset.mpr hn)
  have hword (σ : Ω) : (Block.mk k l f).value (field S z b σ) =
      ∑ y ∈ Fintype.piFinset D, W y * spinWord z b l y σ := by
    change (∏ i, field S z b σ (componentTest (l i) (f i))) = _
    simp only [field_component hS z _ (hD _), Finset.prod_univ_sum, Finset.prod_mul_distrib,
      Fin.prod_const, spinWord, magneticWeight, Function.comp_apply, pow_mul, mul_assoc, W]
  calc
    _ = ∫ σ, ∑ y ∈ Fintype.piFinset D, W y * (X σ * spinWord z b l y σ) ∂ν.toMeasure := by
      apply integral_congr_ae
      refine .of_forall fun σ => ?_
      simp only [hword σ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y ∈ Fintype.piFinset D, W y * (∫ σ, X σ * spinWord z b l y σ ∂ν.toMeasure) := by
      rw [integral_finsetSum _ (fun y _ => ((hX.mul (spinWord_bounded z b l y)).integrable ν).const_mul _)]
      simp only [integral_const_mul]
    _ = _ := by
      unfold gridSum
      rw [tsum_eq_sum (s := Fintype.piFinset D)]
      · exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      · intro y hy
        obtain ⟨i, hi⟩ := not_forall.mp (fun h => hy (Fintype.mem_piFinset.mpr h))
        have hz : magneticWeight f (position b ∘ y) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (hD i (y i) hi)
        rw [hz, zero_mul, mul_zero]

theorem mass {a : ℕ → Spacing} {k : ℕ} {f : Fin k → RealTest}
    (ha : Vanishing a) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    Tendsto (fun i => ∑' x : Fin k → Site,
      (a i).val ^ (3 * k) * magneticWeight f (position (a i) ∘ x)) atTop
      (𝓝 (∏ j, ∫ y, f j y)) := by
  have h := tendsto_sample ha (continuous_magneticWeight f) (compact_magneticWeight hf)
  have hm : (∫ y, magneticWeight f y) = ∏ j, ∫ y, f j y :=
    integral_fintype_prod_volume_eq_prod fun i => ⇑(f i)
  rwa [hm] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Grid
