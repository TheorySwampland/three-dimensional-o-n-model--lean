module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Word
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod

/-! Tensor powers of a weighted sum of magnetic words, including all coincident labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction
open Detect (Row freeCube)
open Length.Weak (level level_pos)
open Panel (Point)
open scoped BigOperators

variable {β D N : ℝ} {ν : Collision.State} {m n p r R : ℕ}

/-- The labels may coincide, even within one word. -/
def spin (i : Fin m → Fin 2) (x : Fin m → Point r) : Observable :=
  fun σ => ∏ j, (σ (x j).val).val (i j)

def packet (i : Fin m → Fin 2) (w : (Fin m → Point r) → ℝ) : Observable :=
  fun σ => 𝔼 x, w x * spin i x σ

def flatten (p m r : ℕ) : (Fin p → Fin m → Point r) ≃ (Fin (p*m) → Point r) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

def colors (p : ℕ) (i : Fin m → Fin 2) (k : Fin (p*m)) : Fin 2 :=
  i (finProdFinEquiv.symm k).2

theorem spin_continuous (i : Fin m → Fin 2) (x : Fin m → Point r) : Continuous (spin i x) :=
  continuous_spinProduct (N := 2) i (Subtype.val ∘ x)

theorem packet_continuous (i : Fin m → Fin 2) (w : (Fin m → Point r) → ℝ) :
    Continuous (packet i w) := by
  unfold packet
  simp only [Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun x _ => (spin_continuous i x).const_mul _).div_const _

theorem packet_depends (i : Fin m → Fin 2) (w : (Fin m → Point r) → ℝ) :
    DependsOn (packet i w) (box r : Set Site) := by
  intro σ τ h
  simp only [packet,spin]
  exact expect_congr rfl fun x _ => congrArg (w x * ·) (prod_congr rfl fun j _ =>
    congrArg (fun u : Spin 2 => u.val (i j)) (h _ (x j).property))

theorem packet_read {l : Observable → ℝ} (hl : Reader β R l) (i : Fin m → Fin 2)
    (w : (Fin m → Point r) → ℝ) : l (packet i w) = 𝔼 x, w x * l (spin i x) := by
  let X := fun σ => ∑ x, w x * spin i x σ
  let c := (Fintype.card (Fin m → Point r) : ℝ)⁻¹
  have he : packet i w = c • X := by
    funext σ
    rw [packet,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
    rfl
  have hx : Continuous X := continuous_finsetSum _ fun x _ => (spin_continuous i x).const_mul _
  rw [he,hl.smul _ _ hx,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  exact congrArg (c * ·) (hl.sum univ w (spin_continuous i))

theorem expect_power {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ℕ) :
    (𝔼 j, w j)^p = 𝔼 x : Fin p → ι, ∏ j, w (x j) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,div_pow,Fintype.sum_pow,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

private theorem spin_product (i : Fin m → Fin 2) (x : Fin p → Fin m → Point r)
    (σ : SpinConfiguration 2) :
    (∏ j, spin i (x j) σ) = spin (colors p i) (flatten p m r x) σ := by
  unfold spin
  rw [← Fintype.prod_prod_type']
  refine Fintype.prod_equiv finProdFinEquiv _ _ fun k => ?_
  change (σ (x k.1 k.2).val).val (i k.2) =
    (σ (x (finProdFinEquiv.symm (finProdFinEquiv k)).1
      (finProdFinEquiv.symm (finProdFinEquiv k)).2).val).val
        (i (finProdFinEquiv.symm (finProdFinEquiv k)).2)
  rw [Equiv.symm_apply_apply]

theorem packet_integral (ν : Collision.State) (p : ℕ) (i : Fin m → Fin 2)
    (w : (Fin m → Point r) → ℝ) :
    (∫ σ, packet i w σ ^ p ∂ν.toMeasure) = 𝔼 x : Fin p → Fin m → Point r,
      (∏ j, w (x j)) * spinMoment ν (colors p i) (Subtype.val ∘ flatten p m r x) := by
  simp only [packet,expect_power,prod_mul_distrib,spin_product]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum]
  · simp only [integral_const_mul,spin,spinMoment,Function.comp_apply]
  intro x _
  exact ((spin_continuous (colors p i) (flatten p m r x)).const_mul _).integrable_of_hasCompactSupport
    (.of_compactSpace _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
end
