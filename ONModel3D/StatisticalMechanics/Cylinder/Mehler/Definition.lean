module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Moment
import Mathlib.Tactic

/-! Gaussian transition kernels at stationary variance one, with the two-arc density of a periodic pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

abbrev ν (I : Type) [Fintype I] : Measure (I → ℝ) := Five.Heat.noise I

/-- A Gaussian density with variance s in each coordinate, relative to Lebesgue measure. -/
def pdf (s : ℝ) (x y : I → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (x i) s.toNNReal (y i)

/-- The transition density with correlation u, relative to the standard Gaussian product. -/
def D (u : ℝ) (x y : I → ℝ) : ℝ := pdf (1 - u ^ 2) (u • x) y / pdf 1 0 y

def trace (I : Type) [Fintype I] (u : ℝ) : ℝ := ((1 - u) ^ Fintype.card I)⁻¹

/-- The normalized transfer amplitude for opposite layers. -/
def U (u : ℝ) (x y : I → ℝ) : ℝ := D u x y / √(trace I (u ^ 2))

/-- One arc of the periodic pair has correlation u and the other has correlation v. -/
def joint (u v : ℝ) (p : (I → ℝ) × (I → ℝ)) : ℝ :=
  D u p.1 p.2 * D v p.1 p.2 / trace I (u * v)

def law (I : Type) [Fintype I] (u v : ℝ) : Measure ((I → ℝ) × (I → ℝ)) :=
  ((ν I).prod (ν I)).withDensity fun p => ENNReal.ofReal (joint u v p)

def variance (u v : ℝ) : ℝ := (1 + u * v) / (1 - u * v)

def cross (u v : ℝ) : ℝ := (u + v) / (1 - u * v)

/-- Conditional variance of the intermediate layer. -/
def bridge (u v : ℝ) : ℝ := (1 - u ^ 2) * (1 - v ^ 2) / (1 - (u * v) ^ 2)

def center (u v x z : ℝ) : ℝ :=
  (u * (1 - v ^ 2) * x + v * (1 - u ^ 2) * z) / (1 - (u * v) ^ 2)

def slope (u v : ℝ) : ℝ := (u + v) / (1 + u * v)

theorem mul_mem (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    u * v ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hu.1 hv.1, (mul_lt_of_lt_one_right hu.1 hv.2).trans hu.2⟩

theorem sq_mem (hu : u ∈ Set.Ioo (0 : ℝ) 1) : u ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [sq]
  exact mul_mem hu hu

theorem var_pos (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - u ^ 2 := sub_pos.mpr (sq_mem hu).2

theorem variance_pos (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    0 < variance u v :=
  div_pos (add_pos zero_lt_one (mul_mem hu hv).1) (sub_pos.mpr (mul_mem hu hv).2)

theorem bridge_pos (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bridge u v :=
  div_pos (mul_pos (var_pos hu) (var_pos hv)) (var_pos (mul_mem hu hv))

theorem trace_pos (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < trace I u :=
  inv_pos.mpr (pow_pos (sub_pos.mpr hu.2) _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
