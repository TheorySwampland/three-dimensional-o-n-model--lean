module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Identity
import Mathlib.Tactic.Abel

/-! The scalar recurrence is linear separately in its two
endpoints. The source determines its signal uniquely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


variable {ι : Type} [Fintype ι] {A : ι → ι → ℕ → ℝ} {u w : ι → ℕ → ℝ}


variable {v : ι → ℕ → ℝ} {d g r : ℕ → ℝ}

theorem unique {w' : ι → ℕ → ℝ}
    (hw : ∀ i n, w i n = u i n + ∑ j, delay (A i j) (w j) n)
    (hw' : ∀ i n, w' i n = u i n + ∑ j, delay (A i j) (w' j) n) :
    w = w' := by
  suffices h : ∀ n i, w i n = w' i n from funext fun i => funext fun n => h n i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    rw [hw,hw']
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    exact Finset.sum_congr rfl fun k hk => by
      have := Finset.mem_range.mp hk
      rw [ih _ (by omega) j]

theorem solves.left_add {u' : ι → ℕ → ℝ} (h : solves A u v d f)
    (h' : solves A u' v r g) : solves A (u+u') v (d+r) (f+g) := by
  obtain ⟨w,hw,hf⟩ := h
  obtain ⟨w',hw',hg⟩ := h'
  refine ⟨w+w',fun i n => ?_,fun n => ?_⟩
  · simp only [Pi.add_apply,hw i n,hw' i n,delay,mul_add,Finset.sum_add_distrib]
    abel
  simp only [Pi.add_apply,hf n,hg n,delay,mul_add,Finset.sum_add_distrib]
  abel

theorem solves.left_smul (h : solves A u v d f) (c : ℝ) :
    solves A (c • u) v (c • d) (c • f) := by
  obtain ⟨w,hw,hf⟩ := h
  refine ⟨c • w,fun i n => ?_,fun n => ?_⟩
  · simp only [Pi.smul_apply,hw i n,delay,smul_add,Finset.smul_sum,mul_smul_comm]
  simp only [Pi.smul_apply,hf n,delay,smul_add,Finset.smul_sum,mul_smul_comm]

theorem solves.right_add {v' : ι → ℕ → ℝ} (h : solves A u v d f)
    (h' : solves A u v' r g) : solves A u (v+v') (d+r) (f+g) := by
  obtain ⟨w,hw,hf⟩ := h
  obtain ⟨w',hw',hg⟩ := h'
  obtain rfl := unique hw hw'
  refine ⟨w,hw,fun n => ?_⟩
  simp only [Pi.add_apply,hf n,hg n,delay,add_mul,Finset.sum_add_distrib]
  abel

theorem solves.right_smul (h : solves A u v d f) (c : ℝ) :
    solves A u (c • v) (c • d) (c • f) := by
  obtain ⟨w,hw,hf⟩ := h
  refine ⟨w,hw,fun n => ?_⟩
  simp only [Pi.smul_apply,hf n,delay,smul_add,Finset.smul_sum,smul_mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
