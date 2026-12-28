module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Integrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Expense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparison with exact integral trajectories on an arbitrary short
control, charged initially to the drift of the moving polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]

/-- The control, the moving polynomials and an exact reference solution
with the same initial values. -/
structure Solution (P : Flow E T) (A : Operator E T) : Prop where
  path : Travel P.v P.velocity
  drift : P.drift.Integrated P.velocity
  row : ∀ r ∈ Ioc (0 : ℝ) 1, (P.table r).Integrated P.velocity
  bounded : ∃ B : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(P.table r).actual (P.v t)‖ + ‖(P.table r).reference t‖ ≤ B
  along : A.Along P

/-- The smallness condition only involves the length. The coefficient
error per unit length can be any nonnegative number. -/
structure Short (P : Flow E T) (A : Operator E T) (k : ℕ) (C e : ℝ) : Prop
    extends P.Solution A where
  positive : 0 < C
  nonneg : 0 ≤ e
  short : 16 * C * Travel.length P.velocity < 1
  bounds : A.Bounds C
  defect : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (P.table r).defect P.v t + P.drift.defect P.v t ≤
      C * (‖P.drift.actual (P.v t)‖ + ‖P.v t‖ ^ k + e)

def moving (P : Flow E T) (t : ℝ) : ℝ := ‖P.drift.actual (P.v t)‖

def stationary (P : Flow E T) (t : ℝ) : ℝ := ‖P.drift.reference t‖

def allowance (P : Flow E T) (k : ℕ) (C e t : ℝ) : ℝ :=
  C * (P.moving t + Travel.length P.velocity ^ k + e)

variable {P : Flow E T} {A : Operator E T} {k : ℕ} {C e : ℝ}

namespace Short

theorem continuous (h : P.Short A k C e) : ContinuousOn P.moving (Icc 0 1) :=
  (h.drift.smooth.continuous.comp_continuousOn h.path.continuous).norm

theorem continuous_allowance (h : P.Short A k C e) :
    ContinuousOn (P.allowance k C e) (Icc 0 1) :=
  continuousOn_const.mul ((h.continuous.add continuousOn_const).add continuousOn_const)

theorem cost_nonneg (h : P.Short A k C e) :
    0 ≤ Travel.cost P.velocity P.moving k e :=
  Travel.cost_nonneg _ (fun _ => norm_nonneg _) _ h.nonneg

theorem allowance_bound [CompleteSpace E] (h : P.Short A k C e)
    {r t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.table r).defect P.v t + P.drift.defect P.v t ≤ P.allowance k C e t :=
  (h.defect r hr t ht).trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (h.path.bound ht) k))
    le_rfl) h.positive.le)

variable [CompleteSpace E] [∀ r, CompleteSpace (T r)]

theorem table (h : P.Short A k C e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.table 1).gap P.v t ≤ 8 * (C * Travel.cost P.velocity P.moving k e) := by
  obtain ⟨B, hb⟩ := h.bounded
  refine table_bound_rate (H := fun r => (P.table r).gap P.v) (B := B)
    (mul_nonneg h.positive.le h.cost_nonneg) (h.path.clock h.positive h.short)
    (fun r hr => (h.row r hr).continuous h.path)
    (fun r hr u hu => ⟨norm_nonneg _, (norm_sub_le _ _).trans (hb r hr u hu)⟩) ?_ t ht
  intro r hr s hs u hu
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr.2⟩
  have hi := (h.row r hr).compare h.path h.continuous_allowance
    ((h.row s hs').continuous h.path)
    (fun t ht => (le_add_of_nonneg_right (norm_nonneg _)).trans (h.allowance_bound hr ht))
    (fun _ ht => h.bounds.loss h.along hr hs ht) hu
  unfold allowance at hi
  rwa [h.path.integral_defect h.continuous] at hi

theorem drift_gap (h : P.Short A k C e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.drift.gap P.v t ≤ 2 * C * Travel.cost P.velocity P.moving k e := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hi := h.drift.compare h.path h.continuous_allowance ((h.row 1 h1).continuous h.path)
    (fun u hu => (le_add_of_nonneg_left (norm_nonneg _)).trans (h.allowance_bound h1 hu))
    (fun _ hu => h.bounds.last h.along hu) ht
  unfold allowance at hi
  rw [h.path.integral_defect h.continuous] at hi
  have hc := mul_nonneg h.positive.le h.cost_nonneg
  have he := h.path.integral_bound ((h.row 1 h1).continuous h.path) (fun _ hu => h.table hu)
    ht (mul_nonneg (by norm_num) hc)
  refine hi.trans ((add_le_add_right (mul_le_mul_of_nonneg_left he h.positive.le) _).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h.short.le hc, hc]

end Short
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow
end
