module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Whole

/-! Use the same moving whole-box coefficient bound for all coefficients through a given order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe

open Finset Filter Real
open scoped Topology Classical

variable {l L : Filter ℕ} {T j : ℕ → ℕ}

open Critical Reference
open Magnetic.Word.Survey (Broad privateLaw sparseCost)
open Magnetic.Actual.Integrability (Whole)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {q : ℕ → ℤ → Letters A}

def size (B i : ℕ) := ⌈exp ((B:ℝ)*i)⌉₊

theorem fits (B i : ℕ) :
    (size B i:ℝ) ≤ exp (((B+1:ℕ):ℝ) * (1+i:ℝ)) := by
  have hh : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hu := one_le_exp_iff.mpr (by positivity : 0 ≤ (B:ℝ)*i)
  refine (Nat.ceil_lt_add_one (exp_pos ((B:ℝ)*i)).le).le.trans ?_
  refine (add_le_add le_rfl hu).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) B]

omit [MeasurableSingletonClass A] in
theorem whole (hj : Tendsto j L atTop) (ht : ∀ᶠ s in L, j s ≤ T s)
    (h : Whole L (scale j) T q U) (k p B : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ s in L, ∀ S ⊆ box (size B (j s)), ∀ x : X, ‖x‖ ≤ 1 →
      At (entries (q s (-(j s:ℤ))) S) U s (-(j s:ℤ)) x k p
        (exp (C * Meet.window (scale j) s)) := by
  induction k with
  | zero =>
    exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ _ _ h => by omega⟩
  | succ k ih =>
    obtain ⟨C,hC,h₁⟩ := ih
    obtain ⟨D,hD,h₂⟩ := h k p (B+1)
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [h₁,h₂,room hj ht,(positive hj).large] with s hs hs' hr hw S hS x hx i hi
    have hn := zero_le_one.trans hw
    rcases (Nat.le_of_succ_le_succ hi).eq_or_lt with rfl|hl
    · have hu := (hr B).1
      rw [← Nat.cast_succ] at hu
      have hv := hs' (-(j s:ℤ)) (by simpa using hu) (hr B).2.1 (hr B).2.2
        (size B (j s)) (by rw [window_eq]; exact fits B (j s)) S hS (fun _ => x) (fun _ => hx)
      exact hv.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) hn))
    exact (hs S hS x hx i hl).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end
