module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Hold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Table
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Step

/-! A field on the ordinary graph is a collection of edges to one
extra vertex. The directed exponential cost is incurred only on the
last step of a path ending at that vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open StatisticalMechanics PhaseDiagram XY XY.Current
open NonGaussian.Bridge
open Susceptibility.Average Rotor Transfer

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E) (ψ : V → ℝ)

def shift : E ⊕ V → ℝ := Sum.elim 0 ψ

omit [Fintype V] [Fintype E] in
theorem shift_neg : shift (-ψ) = -(shift (E := E) ψ) := by
  funext x
  cases x <;> simp [shift]

def Z : Reading V where
  toFun q := total R.graph.charge (R.graph.weaken (extend q)) (shift ψ) 1
  continuous_toFun := by
    simp only [total,generating]
    refine (insertion _).continuous.comp (NormedSpace.exp_continuous.comp ?_)
    exact continuous_finsetSum _ fun d _ =>
      ((((R.graph.continuous_weaken d.1).comp continuous_extend).div_const 2).mul
        continuous_const).smul continuous_const

def leg (x : V) : Reading V :=
  ⟨fun q => displaced R.graph (shift ψ) (extend q) (some x) none,
    (continuous_displaced R.graph _ _ _).comp continuous_extend⟩

theorem Z_pos (q : V → ℝ) : 0 < Z R ψ q :=
  total_pos _ _ _ (R.graph.weaken_nonneg _)

theorem Z_neg : Z R (-ψ) = Z R ψ := by
  ext q
  simp only [Z,ContinuousMap.coe_mk,shift_neg,total_inv,inv_one]

theorem Z_zero : Z R 0 = R.vacuumMap := by
  have he : shift (0 : V → ℝ) = (0 : E ⊕ V → ℝ) := by
    funext x
    cases x <;> rfl
  ext q
  simp only [Z,ContinuousMap.coe_mk,he,total_zero,coefficient_one]
  rfl

theorem Z_weaken {q : V → ℝ} (hq : q ≤ 1) :
    Z R ψ q / Z R ψ 1 ≤ R.Z q / R.Z 1 :=
  total_weaken R.graph.charge _ _ (R.graph.weaken_nonneg _)
    (R.graph.weaken_mono (extend_mono hq))

theorem displaced_none (q : V → ℝ) :
    displaced R.graph (shift ψ) (extend q) none none = Z R ψ q := by
  rw [displaced,extend_none,Real.sqrt_one,one_mul,one_mul,div_self']
  rfl

variable [DecidableEq V]

theorem leg_step (x : V) {q : V → ℝ} (hq : 0 ≤ q) :
    leg R ψ x q = R.f x / 2 * (Real.exp (ψ x) * hold x (Z R ψ) q) +
      step R.base (leg R ψ) x q := by
  let F := fun y => ∫ t in (0 : ℝ)..q x,
    displaced R.graph (shift ψ) (extend (Function.update q x t)) y none
  let c : Option V → ℝ := fun y => if y = none then Real.exp (ψ x) else 1
  have hb (d : Arrow (E ⊕ V)) (hd : R.graph.tail d = some x) :
      Real.exp (FixedCenter.Five.Angular.bias (shift ψ) d) = c (R.graph.head d) := by
    rcases d with ⟨e|z,_|_⟩ <;>
      simp [c,FixedCenter.Five.Angular.bias,shift,Rotor.graph,
        NonGaussian.Bridge.Graph.tail,NonGaussian.Bridge.Graph.head] at hd ⊢
    rw [hd]
  have h := displaced_step R.graph (shift ψ) (extend_nonneg hq)
    (a := some x) (y := none) (by simp)
  simp only [← extend_update,extend_some] at h
  refine h.trans (Eq.trans ?_ (Eq.trans (R.jump_split x (fun y => c y * F y)) ?_))
  · rw [Sector.jump_sum]
    exact Finset.sum_congr rfl fun d hd => by
      rw [hb d (Finset.mem_filter.mp hd).2,mul_assoc]
  · rw [step_eval]
    simp only [F,c,Option.some_ne_none,↓reduceIte,one_mul,displaced_none]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
end
