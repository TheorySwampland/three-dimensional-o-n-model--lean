module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Shift.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Shift.Radius
import Mathlib.Tactic.Positivity

/-! Encode a whole marked observation by bounded tables of its
prefixes. The action reads the table at the prefix with one appended
letter. The estimates use no regularity away from the reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Shift

open BoundedContinuousFunction Selection.Scale

variable {ι : Type} {C : ℝ} {y : List ι → ℂ}

def Estimate (C : ℝ) (y : List ι → ℂ) : Prop :=
  ∀ w : List ι, ‖y w‖ ≤ C^(w.length+1) * w.length.factorial

variable (hc : 0 < C) (hy : Estimate C y)

include hc hy in
theorem bound (a : ℝ) (w u : List ι) :
    ‖mass C a u.length • y (u ++ w)‖ ≤ C * (2*C)^w.length * w.length.factorial := by
  rw [norm_smul,Real.norm_of_nonneg (mass_pos hc _ _).le]
  refine (mul_le_mul_of_nonneg_left (hy _) (mass_pos hc _ _).le).trans ?_
  rw [List.length_append]
  exact scaled hc a _ _

variable [TopologicalSpace (List ι)] [DiscreteTopology (List ι)]

def table (a : ℝ) (w : List ι) : List ι →ᵇ ℂ :=
  ofNormedAddCommGroupDiscrete (fun u => mass C a u.length • y (u ++ w)) _
    (bound hc hy a w)

theorem table_norm (a : ℝ) (w : List ι) :
    ‖table hc hy a w‖ ≤ C * (2*C)^w.length * w.length.factorial :=
  (BoundedContinuousFunction.norm_le (by positivity)).mpr (bound hc hy a w)

theorem table_nil (a : ℝ) (w : List ι) : table hc hy a w [] = y w := by
  change mass C a 0 • y ([] ++ w) = _
  simp [mass]

def feed (C a b : ℝ) (i : ι) (x : List ι →ᵇ ℂ) (u : List ι) : ℂ :=
  (mass C b u.length / mass C a (u.length+1)) • x (u ++ [i])

omit [DiscreteTopology (List ι)] in
include hc in
theorem feed_norm {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (i : ι) (x : List ι →ᵇ ℂ) (u : List ι) :
    ‖feed C a b i x u‖ ≤ 4*C / (b-a) * ‖x‖ := by
  rw [feed,norm_smul,Real.norm_of_nonneg (div_pos (mass_pos hc _ _) (mass_pos hc _ _)).le]
  exact mul_le_mul (cost hc ha hab hb _) (x.norm_coe_le_norm _) (norm_nonneg _)
    (div_pos (by positivity) (sub_pos.mpr hab)).le

def transfer (a b : ℝ) (i : ι) (x : List ι →ᵇ ℂ) : List ι →ᵇ ℂ :=
  if h : 0 < a ∧ a < b ∧ b ≤ 1 then
    ofNormedAddCommGroupDiscrete (feed C a b i x) _ (feed_norm hc h.1 h.2.1 h.2.2 i x)
  else 0

theorem transfer_norm {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (i : ι) (x : List ι →ᵇ ℂ) :
    ‖transfer hc a b i x‖ ≤ 4*C / (b-a) * ‖x‖ := by
  rw [transfer,dite_eq_left (show 0 < a ∧ a < b ∧ b ≤ 1 from ⟨ha,hab,hb⟩)]
  exact (BoundedContinuousFunction.norm_le
    (mul_nonneg (div_pos (by positivity) (sub_pos.mpr hab)).le (norm_nonneg _))).mpr
      (feed_norm hc ha hab hb i x)

theorem transfer_table {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (i : ι) (w : List ι) :
    transfer hc a b i (table hc hy a w) = table hc hy b (i :: w) := by
  rw [transfer,dite_eq_left (show 0 < a ∧ a < b ∧ b ≤ 1 from ⟨ha,hab,hb⟩)]
  ext u : 1
  change (mass C b u.length / mass C a (u.length+1)) •
    (mass C a (u ++ [i]).length • y ((u ++ [i]) ++ w)) =
      mass C b u.length • y (u ++ i :: w)
  rw [List.length_append,List.length_singleton,smul_smul,
    div_mul_cancel₀ _ (mass_pos hc _ _).ne',List.append_assoc,List.singleton_append]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Shift
end
