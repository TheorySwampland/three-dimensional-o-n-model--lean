module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Separate.Pair

/-! The four signed labels of the simultaneous separated limit. A single and a double have their own normalizations. Only separated-site estimates use these normalizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic

open MeasureTheory Threshold Dipole
open StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open Qualification (amplitude amplitude_pos)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {x y : ι → Site} {r L : ℕ} {U B C K : ℝ}

inductive Label
  | plus | minus | doublePlus | doubleMinus
  deriving DecidableEq, Fintype

namespace Label

def flip : Label → Label
  | plus => minus
  | minus => plus
  | doublePlus => doubleMinus
  | doubleMinus => doublePlus

def atom (x : Site) : Label → XY.Charge Site
  | plus => evaluation x
  | minus => (evaluation x)⁻¹
  | doublePlus => evaluation x ^ 2
  | doubleMinus => (evaluation x ^ 2)⁻¹

def unit (s b : ℝ) : Label → ℝ
  | plus | minus => s
  | doublePlus | doubleMinus => b

def initial : Label → Remove.Label
  | plus => .pos
  | minus => .neg
  | doublePlus => .twoPos
  | doubleMinus => .twoNeg

theorem atom_flip (a : Label) (x : Site) : atom x a.flip = (atom x a)⁻¹ := by
  cases a <;> simp [atom,flip]

theorem unit_flip (a : Label) (s b : ℝ) : unit s b a.flip = unit s b a := by
  cases a <;> rfl

theorem unit_pos (a : Label) (hU : 0 < U) (hB : 0 < B) : 0 < unit U B a := by
  cases a <;> first | exact hU | exact hB

theorem atom_initial (a : Label) (x y : Site) : Remove.Label.atom x y a.initial = atom x a := by
  cases a <;> rfl

theorem fee_initial (a : Label) (U B : ℝ) :
    Remove.Label.fee U B a.initial = unit (2*Real.sqrt U) (4*B) a := by cases a <;> rfl

end Label

def product (q : ι → Label) (x : ι → Site) := ∏ i, Label.atom (x i) (q i)
def scale (q : ι → Label) (s b : ℝ) := ∏ i, Label.unit s b (q i)
def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (q : ι → Label)
    (x : ι → Site) := corr ν (product q x)
def norm (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (q : ι → Label) :=
  scale q (Real.sqrt (axial ν R)) (amplitude ν R)
def kernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (q : ι → Label)
    (x : ι → Site) := value ν q x / norm ν R q

theorem norm_pos (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (q : ι → Label) :
    0 < norm ν R q :=
  Finset.prod_pos fun _ _ => Label.unit_pos _ (Real.sqrt_pos_of_pos (axial_pos hν _))
    (amplitude_pos hν _)

theorem kernel_nonneg (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (q : ι → Label)
    (x : ι → Site) : 0 ≤ kernel ν R q x :=
  div_nonneg (corr_nonneg hν _) (norm_pos hν _ _).le

theorem of_uniform [DecidableEq ι] {V : ι → ι → ℝ}
    (h : Remove.Uniform ν x y V U B) (q : ι → Label) :
    value ν q x ≤ scale q (2*Real.sqrt U) (4*B) := by
  have he := h.bound (Label.initial ∘ q)
  simpa only [Remove.Bound,Remove.word,Remove.cost,Function.comp_def,
    Label.atom_initial,Label.fee_initial] using! he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic
end
