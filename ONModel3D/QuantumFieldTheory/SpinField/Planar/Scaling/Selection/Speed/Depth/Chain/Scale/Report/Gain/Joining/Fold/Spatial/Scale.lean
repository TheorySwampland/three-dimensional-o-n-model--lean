module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Scope

/-! Widen the common error envelope and specialize to a pair of nested
fractional radii. The scalar coefficient at the diagonal is not enlarged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

open Filter

variable {X : Type} [NormedAddCommGroup X]
    {l : Filter ℕ} {T : ℕ → ℕ} {u : ℕ → ℕ → Letters A} {W : ℕ → X → ℕ → ℕ → Rule A}
    {G : ℕ → ℕ → Test A N} {d t z L : ℕ} {γ : ℝ}

theorem Rates.weaken {U : ℕ → Rule A} {hn : n ≤ m} {hm : m ≤ N}
    (h : Rates p q U hn hm k R r B E) (hb : 0 ≤ B) (he : E ≤ H) :
    Rates p q U hn hm k R r B H :=
  ⟨h.diagonal.mono le_rfl (mul_le_mul_of_nonneg_left he hb),
   fun i hi => (h.other i hi).mono le_rfl (mul_le_mul_of_nonneg_left he hb)⟩

theorem Prefix.weaken {v : ℕ → Letters A} {hm : m ≤ N}
    (h : Prefix v G hm t k r D E) (hd : 0 ≤ D) (he : E ≤ H) :
    Prefix v G hm t k r D H :=
  fun i hi d h' => (h i hi d h').mono le_rfl le_rfl le_rfl
    (mul_le_mul_of_nonneg_right he hd)

theorem geometry {Q : ℕ} (hL : 0 < L)
    (h : (Q+finer L P+4*L)*(1+n) ≤ N) :
    Q*(1+n) ≤ N ∧ n ≤ N/L ∧ 4 ≤ N/L ∧ L ≤ N ∧
    N / finer L P ≤ N / L ∧ P * (1 + N / finer L P) ≤ N / L := by
  have hh := h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hh
  have hh' : 1*L*n ≤ finer L P*n := by
    apply Nat.mul_le_mul_right
    rw [one_mul]
    exact Nat.le_mul_of_pos_right L (by omega : 0 < 2*(P+1))
  rw [one_mul] at hh'
  refine ⟨by rw [Nat.mul_add,Nat.mul_one]; omega,(Nat.le_div_iff_mul_le hL).mpr ?_,(Nat.le_div_iff_mul_le hL).mpr ?_,
    by omega,nested hL (by omega)⟩
  · rw [Nat.mul_comm]; omega
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
