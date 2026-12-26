module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Result
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! One normalized opposite-layer amplitude per real Fourier pair and products over finite sets of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {N L : ℕ+} {r R M : ℕ} {S : Finset Label} {τ : Momentum → ℂ}

abbrev Space (N : ℕ+) := Mehler.Pair (Index N)
abbrev Block (N : ℕ+) (S : Finset Label) := ↥S → Space N

abbrev base (N : ℕ+) : Measure (Space N) := (ν (Index N)).prod (ν (Index N))

abbrev reference (N : ℕ+) (S : Finset Label) : Measure (Block N S) :=
  Measure.pi fun _ => base N

def amplitude (r : ℕ) (k : Label) (p : Space N) : ℝ :=
  U (half r k.val) p.1 p.2

def field (r : ℕ) (x : Block N S) : ℝ := ∏ k : ↥S, amplitude r k.val (x k)

def rotate (g : H N) (τ : Momentum → ℂ) (k : Label) (p : Space N) : Space N :=
  (p.1, rotatePair g τ k.val *ᵥ p.2)

def turn (g : H N) (τ : Momentum → ℂ) (x : Block N S) : Block N S :=
  fun k => rotate g τ k.val (x k)

def moment (N : ℕ+) (r R : ℕ) (k : Label) : ℝ :=
  ∫ p, amplitude r k p ^ 4 / amplitude R k p ^ 2 ∂base N

def mass (N : ℕ+) (r R : ℕ) (k : Label) : ℝ :=
  ∫ p, amplitude r k p * amplitude R k p ∂base N

def affinity (r : ℕ) (g : H N) (τ : Momentum → ℂ) (k : Label) : ℝ :=
  ∫ p, amplitude r k p * amplitude r k (rotate g τ k p) ∂base N

theorem amplitude_pos (hr : 0 < r) (k : Label) (p : Space N) : 0 < amplitude r k p :=
  U_pos (half_mem hr _) _ _

theorem field_pos (hr : 0 < r) (x : Block N S) : 0 < field r x :=
  prod_pos fun _ _ => amplitude_pos hr _ _

theorem continuous_amplitude (N : ℕ+) (r : ℕ) (k : Label) :
    Continuous (amplitude (N := N) r k) :=
  continuous_U _

theorem continuous_field (N : ℕ+) (S : Finset Label) (r : ℕ) :
    Continuous (field (N := N) (S := S) r) :=
  continuous_finsetProd _ fun k _ =>
    (continuous_amplitude N r k.val).comp (continuous_apply k)

theorem continuous_rotate (g : H N) (τ : Momentum → ℂ) (k : Label) :
    Continuous (rotate g τ k) :=
  continuous_fst.prodMk ((rotatePair g τ k.val).toLin'.continuous_of_finiteDimensional.comp
    continuous_snd)

theorem continuous_turn (S : Finset Label) (g : H N) (τ : Momentum → ℂ) :
    Continuous (turn (S := S) g τ) :=
  continuous_pi fun k => (continuous_rotate g τ k.val).comp (continuous_apply k)

theorem probability (N : ℕ+) (S : Finset Label) : IsProbabilityMeasure (reference N S) :=
  inferInstance

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
