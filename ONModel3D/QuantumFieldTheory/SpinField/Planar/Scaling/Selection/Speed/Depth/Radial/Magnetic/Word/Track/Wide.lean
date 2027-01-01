module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Broad

/-! Control arbitrary kernels at every intermediate position in the allowed time span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset Real Filter
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Survey (sparseCost)
open Magnetic.Word.Probe (Reads)
open Magnetic.Actual.Integrability (Whole)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {q : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {j T : ℕ → ℕ}

def Long (l : Filter ℕ) (j T : ℕ → ℕ) :=
  ∀ B : ℕ, ∀ᶠ s in l, B*j s + 2 ≤ T s

def Wide (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (i : ℤ)
    (j k p B : ℕ) (C : ℝ) :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ S ⊆ box (Probe.size B j), ∀ {I : Type} [Fintype I]
    (F : Kernel (↥S → A) I), sparseCost F.mass U s i x k p ≤ exp (C*j)

theorem window_bound {B C : ℕ} {s : ℕ} {i : ℤ} (h : B ≤ C) (hi : i.natAbs ≤ B*j s) :
    (i.natAbs:ℝ) ≤ C*Meet.window (Probe.scale j) s := by
  rw [Probe.window_eq]
  exact (Nat.cast_le.mpr (hi.trans (Nat.mul_le_mul_right _ h))).trans
    (by rw [Nat.cast_mul]; gcongr; exact le_add_of_nonneg_left zero_le_one)

omit [MeasurableSingletonClass A] in
theorem whole (hj : Tendsto j l atTop) (ht : Long l j T)
    (h : Whole l (Probe.scale j) T q U) (k p B : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ B*j s →
      ∀ S ⊆ box (Probe.size B (j s)), ∀ x : X, ‖x‖ ≤ 1 →
        Probe.At (entries (q s i) S) U s i x k p (exp (C * Meet.window (Probe.scale j) s)) := by
  induction k with
  | zero => exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ _ _ _ _ h => by omega⟩
  | succ k ih =>
    obtain ⟨C,hC,h₁⟩ := ih
    obtain ⟨D,hD,h₂⟩ := h k p (B+1)
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [h₁,h₂,ht B,(Probe.positive hj).large] with s hs hs' hr hw i hi S hS x hx d hd
    have hn := zero_le_one.trans hw
    rcases (Nat.le_of_succ_le_succ hd).eq_or_lt with rfl|hl
    · have hv := hs' i (window_bound (Nat.le_succ B) hi) (by omega) (by omega)
        (Probe.size B (j s)) (by rw [Probe.window_eq]; exact Probe.fits B (j s)) S hS
        (fun _ => x) (fun _ => hx)
      exact hv.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) hn))
    exact (hs i hi S hS x hx d hl).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
