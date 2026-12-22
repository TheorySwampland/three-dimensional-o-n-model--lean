module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law

/-! Finite zero-field XY graphs and the two end factors of an ordinary bridge.
The parameter at a vertex is its remaining **squared** radius. The partition
function is retained in `source` and removed in `response`, as in
`non-gaussianity/clock/active.md` and `os/vector/suffix.md`, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics.PhaseDiagram XY

/-- An undirected bond occurs once in `E`. Both directions have rate `J / 2`. -/
structure Graph (I E : Type) where
  left : E → I
  right : E → I
  coupling : E → ℝ
  nonneg : ∀ e, 0 ≤ coupling e

variable {I E : Type}

namespace Graph

variable (g : Graph I E)

def charge (e : E) : Charge I := evaluation (g.left e) / evaluation (g.right e)

/-- The arrow paired to an incoming positive label at `tail` carries the
character of `head` divided by that of `tail`. -/
def tail (d : Current.Arrow E) : I := if d.2 then g.right d.1 else g.left d.1

def head (d : Current.Arrow E) : I := if d.2 then g.left d.1 else g.right d.1

theorem direction_eq (d : Current.Arrow E) :
    Current.direction g.charge d = evaluation (g.head d) / evaluation (g.tail d) := by
  rcases d with ⟨e, _ | _⟩ <;> simp [Current.direction,charge,head,tail]

def weaken (q : I → ℝ) (e : E) : ℝ :=
  g.coupling e * Real.sqrt (q (g.left e)) * Real.sqrt (q (g.right e))

theorem weaken_nonneg (q : I → ℝ) (e : E) : 0 ≤ g.weaken q e :=
  mul_nonneg (mul_nonneg (g.nonneg e) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem weaken_mono {q r : I → ℝ} (h : q ≤ r) (e : E) : g.weaken q e ≤ g.weaken r e :=
  mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h _)) (g.nonneg _))
    (Real.sqrt_le_sqrt (h _)) (Real.sqrt_nonneg _)
    (mul_nonneg (g.nonneg _) (Real.sqrt_nonneg _))

@[simp] theorem weaken_one : g.weaken 1 = g.coupling := by
  funext e
  simp [weaken]

variable [Fintype E] [DecidableEq I]

/-- Sum the rates of all arrows with given endpoints, including parallel bonds. -/
def jump (a b : I) : ℝ :=
  ∑ d : Current.Arrow E, if g.tail d = a ∧ g.head d = b then Current.rate g.coupling d else 0

theorem jump_nonneg (a b : I) : 0 ≤ g.jump a b :=
  Finset.sum_nonneg fun d _ => ite_nonneg (Current.rate_nonneg g.nonneg d) le_rfl

end Graph

variable [Fintype I] [Fintype E] (g : Graph I E)

/-- The unnormalized vacuum at the remaining squared radii. -/
def vacuum (q : I → ℝ) : ℝ := partition g.charge (g.weaken q) 1

/-- The unnormalized two-point insertion, including both external radii. -/
def source (q : I → ℝ) (a b : I) : ℝ :=
  Real.sqrt (q a) * Real.sqrt (q b) *
    coefficient g.charge (g.weaken q) (evaluation a / evaluation b)

/-- Mass after division by the current vacuum, with the external radii retained. -/
def response (q : I → ℝ) (a b : I) : ℝ :=
  Real.sqrt (q a) * Real.sqrt (q b) *
    fourier g.charge (g.weaken q) (evaluation a / evaluation b)

theorem vacuum_pos (q : I → ℝ) : 0 < vacuum g q := partition_pos _ _ _

theorem source_nonneg (q : I → ℝ) (a b : I) : 0 ≤ source g q a b :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (coefficient_nonneg _ (g.weaken_nonneg q) _)

theorem response_eq (q : I → ℝ) (a b : I) :
    response g q a b = source g q a b / vacuum g q := by
  rw [response,fourier,source,vacuum,mul_div_assoc]

theorem source_eq (q : I → ℝ) (a b : I) :
    source g q a b = vacuum g q * response g q a b := by
  rw [response_eq,mul_div_cancel₀ _ (vacuum_pos g q).ne']

theorem response_nonneg (q : I → ℝ) (a b : I) : 0 ≤ response g q a b := by
  rw [response_eq]
  exact div_nonneg (source_nonneg _ _ _ _) (vacuum_pos _ _).le

theorem response_le (q : I → ℝ) (a b : I) :
    response g q a b ≤ Real.sqrt (q a) * Real.sqrt (q b) :=
  mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Current.fourier_le_one _ _ _)

theorem response_mono {q r : I → ℝ} (h : q ≤ r) (a b : I) :
    response g q a b ≤ response g r a b := by
  unfold response
  refine mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt (h _)) (Real.sqrt_le_sqrt (h _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ (fourier_nonneg _ (g.weaken_nonneg q) _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [fourier_eq,fourier_eq]
  exact comparison _ (g.weaken_nonneg q) (g.weaken_mono h) _ _ _

theorem response_comm (q : I → ℝ) (a b : I) :
    response g q a b = response g q b a := by
  rw [response,response,mul_comm (Real.sqrt (q a)),← Current.fourier_inv,inv_div]

theorem response_self {q : I → ℝ} (hq : 0 ≤ q) (a : I) : response g q a a = q a := by
  rw [response,div_self',fourier_one,mul_one,Real.mul_self_sqrt (hq a)]

@[simp] theorem response_one (a b : I) :
    response g 1 a b = fourier g.charge g.coupling (evaluation a / evaluation b) := by
  simp [response]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
