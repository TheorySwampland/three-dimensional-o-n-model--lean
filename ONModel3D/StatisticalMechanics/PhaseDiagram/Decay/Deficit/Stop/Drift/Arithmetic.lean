module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Fee
import Mathlib.Tactic.Linarith

/-! Arithmetic of the simultaneous mark bounds, positive/insert.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {R : ℕ} {I I' : Mark R}
  {p δ B C D c : ℝ} {X Y : Ω → ℝ}

theorem moment_le {q : ℝ} (hp : 0 ≤ q) (hX : ∀ ω, 0 ≤ X ω) (h : ∀ ω, X ω ≤ Y ω) :
    T.moment q X ≤ T.moment q Y :=
  Schatten.Tree.moment_mono hp fun ω => by
    rw [abs_of_nonneg (hX ω),abs_of_nonneg ((hX ω).trans (h ω))]
    exact h ω

theorem One.le (h : One T p δ B C I X) (hp : 0 ≤ p)
    (hY : ∀ ω, 0 ≤ Y ω) (he : ∀ ω, Y ω ≤ X ω) : One T p δ B C I Y :=
  ⟨hY,fun ω => (he ω).trans (h.weak ω),(moment_le hp hY he).trans h.strong⟩

theorem Two.le (h : Two T p δ B C I I' X) (hp : 0 ≤ p)
    (hY : ∀ ω, 0 ≤ Y ω) (he : ∀ ω, Y ω ≤ X ω) : Two T p δ B C I I' Y :=
  ⟨hY,fun ω => (he ω).trans (h.weak ω),(moment_le hp hY he).trans h.left,
    (moment_le hp hY he).trans h.right,(moment_le (by positivity) hY he).trans h.both⟩

theorem One.mono (h : One T p δ B C I X) (hB : 0 ≤ B) (he : C ≤ D) : One T p δ B D I X := by
  have hi := I.size_pos
  exact ⟨h.nonneg,fun ω => (h.weak ω).trans (by gcongr),h.strong.trans (by gcongr)⟩

theorem Two.mono (h : Two T p δ B C I I' X) (hB : 0 ≤ B) (he : C ≤ D) :
    Two T p δ B D I I' X := by
  have hi := I.size_pos
  have hj := I'.size_pos
  exact ⟨h.nonneg,fun ω => (h.weak ω).trans (by gcongr),h.left.trans (by gcongr),
    h.right.trans (by gcongr),h.both.trans (by gcongr)⟩

theorem One.add (h : One T p δ B C I X) (hp : 1 ≤ p) (h' : One T p δ B D I Y) :
    One T p δ B (C+D) I (fun ω => X ω + Y ω) := by
  refine ⟨fun ω => add_nonneg (h.nonneg ω) (h'.nonneg ω),
    fun ω => (add_le_add (h.weak ω) (h'.weak ω)).trans_eq ?_,
    (T.moment_add_le hp X Y).trans ((add_le_add h.strong h'.strong).trans_eq ?_)⟩ <;> ring

theorem Two.add (h : Two T p δ B C I I' X) (hp : 2 ≤ p) (h' : Two T p δ B D I I' Y) :
    Two T p δ B (C+D) I I' (fun ω => X ω + Y ω) := by
  have h₁ := T.moment_add_le (show 1 ≤ p by linarith) X Y
  have h₂ := T.moment_add_le (show 1 ≤ p/2 by linarith) X Y
  refine ⟨fun ω => add_nonneg (h.nonneg ω) (h'.nonneg ω),
    fun ω => (add_le_add (h.weak ω) (h'.weak ω)).trans_eq ?_,
    h₁.trans ((add_le_add h.left h'.left).trans_eq ?_),
    h₁.trans ((add_le_add h.right h'.right).trans_eq ?_),
    h₂.trans ((add_le_add h.both h'.both).trans_eq ?_)⟩ <;> ring

theorem One.scale (h : One T p δ B C I X) (hp : 0 < p) (hc : 0 ≤ c) :
    One T p δ B (c*C) I (fun ω => c * X ω) := by
  refine ⟨fun ω => mul_nonneg hc (h.nonneg ω),fun ω =>
    (mul_le_mul_of_nonneg_left (h.weak ω) hc).trans_eq (by ring),?_⟩
  rw [T.moment_smul hp,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left h.strong hc).trans_eq (by ring)

theorem Two.scale (h : Two T p δ B C I I' X) (hp : 0 < p) (hc : 0 ≤ c) :
    Two T p δ B (c*C) I I' (fun ω => c * X ω) := by
  refine ⟨fun ω => mul_nonneg hc (h.nonneg ω),fun ω =>
    (mul_le_mul_of_nonneg_left (h.weak ω) hc).trans_eq (by ring),?_,?_,?_⟩
  · rw [T.moment_smul hp,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left h.left hc).trans_eq (by ring)
  · rw [T.moment_smul hp,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left h.right hc).trans_eq (by ring)
  · rw [T.moment_smul (by positivity : 0 < p/2),abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left h.both hc).trans_eq (by ring)

theorem Two.swap (h : Two T p δ B C I I' X) : Two T p δ B C I' I X :=
  ⟨h.nonneg,fun ω => (h.weak ω).trans_eq (by ring),h.right.trans_eq (by ring),
    h.left.trans_eq (by ring),h.both.trans_eq (by ring)⟩

theorem One.of_const (hp : 0 < p) (hB : 1 ≤ B) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hX : ∀ ω, 0 ≤ X ω) (h : ∀ ω, X ω ≤ C * I.size^δ) : One T p δ B C I X := by
  have hi := I.size_pos
  refine ⟨hX,fun ω => (h ω).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hi I.size_le (by linarith)) hC),?_⟩
  refine (T.moment_le_of_le hp (c := C * I.size^δ) ?_ (by positivity)).trans ?_
  · intro ω; rw [abs_of_nonneg (hX ω)]; exact h ω
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hB) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
