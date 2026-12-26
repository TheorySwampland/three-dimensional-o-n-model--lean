module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! Equal time steps of a finite Gaussian path. The reverse innovation is the
residual after projecting the earlier position on the later one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

abbrev Sample (m : ℕ) (ι : Type) := Fin m → ι → ℝ
abbrev State (ι : Type) := ι → ℝ

def step (ι : Type) [Fintype ι] (Δ : ℝ) : Measure (State ι) :=
  Measure.pi fun _ => gaussianReal 0 Δ.toNNReal

def law (m : ℕ) (ι : Type) [Fintype ι] (Δ : ℝ) : Measure (Sample m ι) :=
  Measure.pi fun _ => step ι Δ

variable {ι : Type} {m : ℕ} {Δ b r : ℝ}

def X (W : Sample m ι) (j : ℕ) : State ι :=
  ∑ l : Fin m with l.val < j, W l

def residual (W : Sample m ι) (j : Fin m) (i : ι) : ℝ :=
  X W j.val i - (j.val:ℝ)/(j.val+1:ℝ) * X W (j.val+1) i

def maximum (W : Sample m ι) (i : ι) : ℝ :=
  (Finset.univ : Finset (Fin (m+1))).sup' Finset.univ_nonempty fun k => |X W k.val i|

variable [Fintype ι]

def forward (Δ : ℝ) (a : Fin m → State ι → State ι) (W : Sample m ι) :=
  ∑ j : Fin m, ∑ i, (a j (X W j.val) i * W j i - Δ/2 * (a j (X W j.val) i)^2)

def backward (Δ : ℝ) (a : Fin m → State ι → State ι) (W : Sample m ι) :=
  ∑ j : Fin m, ∑ i, (a j (X W (j.val+1)) i * residual W j i -
    Δ/2 * (a j (X W (j.val+1)) i)^2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
