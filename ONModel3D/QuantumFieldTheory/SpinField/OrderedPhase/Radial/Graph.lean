module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Split
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Association

/-! Finite graph with two possibly different ferromagnetic couplings as in
continuity/small.md, lines 68–70. The weight w is allowed to tilt one edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Critical.AxialComparison
open scoped unitInterval

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} {V E : Type}

def left (x y : V) (s : V → Coords) := pair (s x).1 (s y).1
def right (x y : V) (s : V → Coords) := pair (s x).2 (s y).2
def spin (x : V) (s : V → Coords) := (s x).1.1

theorem continuous_left (x y : V) : Continuous (left x y) := by
  unfold left pair
  fun_prop

theorem continuous_right (x y : V) : Continuous (right x y) := by
  unfold right pair
  fun_prop

theorem continuous_spin (x : V) : Continuous (spin x) := by
  unfold spin
  fun_prop

theorem left_sample (P Q : Sector) (u : V → I) (a : V → P.Ω) (b : V → Q.Ω) (x y : V) :
    left x y (sample P Q u a b) = (radius u x * radius u y) * edge P.dir x y a := by
  simp only [left, sample, assemble, edge, pair, radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem right_sample (P Q : Sector) (u : V → I) (a : V → P.Ω) (b : V → Q.Ω) (x y : V) :
    right x y (sample P Q u a b) =
      (radius (otherBlock u) x * radius (otherBlock u) y) * edge Q.dir x y b := by
  simp only [right, sample, assemble, edge, pair, radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    otherBlock, Function.comp_apply, unitInterval.coe_symm_eq]
  ring

theorem left_diagonal (P Q : Sector) (u : V → I) (a : V → P.Ω) (b : V → Q.Ω) (x : V) :
    left x x (sample P Q u a b) = (u x).val := by
  rw [left_sample, edge, P.unit (a x), mul_one, ← sq, radius, Real.sq_sqrt (u x).property.1]

theorem spin_sample (P Q : Sector) (u : V → I) (a : V → P.Ω) (b : V → Q.Ω) (x : V) :
    spin x (sample P Q u a b) = radius u x * face P.dir x a := rfl

structure Graph (V E : Type) where
  x : E → V
  y : E → V
  J : E → ℝ
  K : E → ℝ
  h : V → ℝ
  g : V → ℝ
  hJ : 0 ≤ J
  hK : 0 ≤ K
  hh : 0 ≤ h
  hg : 0 ≤ g

variable [Fintype V] [Fintype E]

def Graph.boltzmann (S : Graph V E) (s : V → Coords) : ℝ :=
  Real.exp ((∑ e, (S.J e * left (S.x e) (S.y e) s + S.K e * right (S.x e) (S.y e) s)) +
    ∑ v, (S.h v * spin v s + S.g v * (s v).2.1))

theorem Graph.continuous_boltzmann (S : Graph V E) : Continuous S.boltzmann := by
  unfold Graph.boltzmann
  refine Continuous.rexp (Continuous.add (continuous_finsetSum _ fun _ _ =>
    (continuous_const.mul (continuous_left _ _)).add
      (continuous_const.mul (continuous_right _ _))) ?_)
  exact continuous_finsetSum _ fun v _ =>
    (continuous_const.mul (continuous_spin v)).add (continuous_const.mul
      (continuous_fst.comp (continuous_snd.comp (continuous_apply v))))

theorem Graph.boltzmann_sample (S : Graph V E) (P Q : Sector)
    (u : V → I) (a : V → P.Ω) (b : V → Q.Ω) :
    S.boltzmann (sample P Q u a b) =
      factor P.dir S.x S.y S.J S.h u a * factor Q.dir S.x S.y S.K S.g (otherBlock u) b := by
  rw [Graph.boltzmann, factor, factor, ← Real.exp_add]
  simp only [Finset.sum_add_distrib, left_sample, right_sample, spin_sample,
    bondStrength, mul_assoc]
  rw [add_add_add_comm]
  rfl

structure Density (D : Split A i j) (S : Graph V E) (ν : Measure (V → Spin N))
    (w : (V → Spin N) → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  integral : ∀ (H : (V → Coords) → ℝ), Continuous H →
    (∫ η, w η * H (D.coord ∘ η) ∂ν) =
      c * ∫ η, H (D.coord ∘ η) * S.boltzmann (D.coord ∘ η) ∂spinProduct N V

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
