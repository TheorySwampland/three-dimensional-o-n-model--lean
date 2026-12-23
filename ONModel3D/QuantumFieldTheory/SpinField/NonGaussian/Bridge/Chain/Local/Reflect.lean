module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Tilt

/-! Leg windows which are symmetric in the plane orthogonal to the first axis. The mirrored pair of marks is positive on them, and close marks replace the pair of marks by one, so the pairs of legs form a positive matrix of rank one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open Harmonic.Magnetic (length length_pos)
open Harmonic.Pair (axisPoint)
open scoped ENNReal Topology

variable {F : Field} {t L ε : ℝ} {a b f g p : Point 2 → ℝ} {x y : Point 2}

/-- The reflection of the first coordinate. -/
def fold (q : Point 2) : Point 2 := Function.update q 0 (-q 0)

/-- Rotations of the crossed marks and the positivity of a mirrored pair of marks. -/
structure Mirrored (F : Field) (t : ℝ) : Prop where
  rotate : ∀ a b (Q : Matrix (Fin 3) (Fin 3) ℝ), Q.transpose*Q = 1 → Leg t a → Leg t b →
    Leg t (fun q => a (Q.mulVec q)) → Leg t (fun q => b (Q.mulVec q)) → ∀ y, ‖y‖ < t → ‖Q.mulVec y‖ < t →
      F.n (fun q => a (Q.mulVec q)) (fun q => b (Q.mulVec q)) 0 y = F.n a b 0 (Q.mulVec y)
  reflect : ∀ a b s, Leg t a → Leg t b → (∀ q, a (fold q) = a q) → (∀ q, b (fold q) = b q) → 0 < s → s < t →
    ∀ u v : ℝ, 0 ≤ u^2*F.n a a (axisPoint (-s)) (axisPoint s) + u*v*(F.n a b (axisPoint (-s)) (axisPoint s) +
      F.n b a (axisPoint (-s)) (axisPoint s)) + v^2*F.n b b (axisPoint (-s)) (axisPoint s)

/-- The closed shell which contains all leg windows. -/
def belt (t L : ℝ) : Set (Point 2) := {q | 4*t ≤ ‖q‖ ∧ ‖q‖ ≤ 16*L}

theorem belt_compact : IsCompact (belt t L) := by
  have : belt t L = closedBall 0 (16*L) ∩ {q | 4*t ≤ ‖q‖} := by
    ext q; simp [belt,and_comm]
  rw [this]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem axis_norm (s : ℝ) : ‖axisPoint s‖ = |s| := by rw [axisPoint,Pi.norm_single,Real.norm_eq_abs]

theorem norm_length (y : Point 2) : ‖y‖ ≤ length y ∧ length y ≤ 3*‖y‖ := by
  have h := Harmonic.Magnetic.length_sq y
  have h₀ : 0 ≤ length y := norm_nonneg _
  constructor
  · refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ h₀
    rw [h]
    exact Finset.single_le_sum (f := fun i => (y i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [h]
    refine (Finset.sum_le_sum fun i _ => sq_le_sq' (by
      linarith only [neg_abs_le (y i),norm_le_pi_norm y i,Real.norm_eq_abs (y i)])
        ((le_abs_self _).trans (norm_le_pi_norm y i))).trans ?_
    simp
    linarith only [sq_nonneg ‖y‖,mul_pow 3 ‖y‖ 2]

/-- The window seen after a small rotation and a small translation. -/
def turned (Q : Matrix (Fin 3) (Fin 3) ℝ) (h : Point 2) (f : Point 2 → ℝ) : Point 2 → ℝ :=
  fun q => f (Q.transpose.mulVec (q-h))

theorem Law.turned_n (S : Law F t) (M : Mirrored F t) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose*Q = 1)
    {h : Point 2} (hf : Leg t f) (hg : Leg t g) (h₁ : Leg t (turned Q 0 f)) (h₂ : Leg t (turned Q 0 g))
    (h₃ : Leg t (turned Q h f)) (h₄ : Leg t (turned Q h g)) (hy : ‖y‖ < t) (hy' : ‖Q.mulVec y‖ < t)
    (hh : ‖h‖ < t) (hh' : ‖Q.mulVec y+h‖ < t) :
    F.n f g 0 y = F.n (turned Q h f) (turned Q h g) h (Q.mulVec y+h) := by
  have e (f : Point 2 → ℝ) : (fun q => turned Q 0 f (Q.mulVec q)) = f := funext fun q => by
    rw [turned,sub_zero,Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec]
  have e' (f : Point 2 → ℝ) : move h (turned Q 0 f) = turned Q h f := funext fun q => by
    rw [move,turned,turned,sub_zero]
  have r := M.rotate (turned Q 0 f) (turned Q 0 g) Q hQ h₁ h₂ (by rwa [e]) (by rwa [e]) y hy hy'
  rw [e,e] at r
  have s := S.move_n (turned Q 0 f) (turned Q 0 g) 0 (Q.mulVec y) h h₁ h₂ (by rwa [e']) (by rwa [e'])
    (by rw [norm_zero]; exact S.pos) hy' (by rwa [zero_add]) hh'
  rw [e',e',zero_add] at s
  rw [r,s]

/-- Close legs have close crossed marks. -/
theorem Law.close_n (S : Law F t) {C : ℝ} (hf : Leg t f) (hg : Leg t g) (ha : Leg t a) (hb : Leg t b)
    (hp : Leg t p) (hε : 0 ≤ ε) (hC : 0 ≤ C) (h₁ : f ≤ a+ε • p) (h₂ : g ≤ b+ε • p) (h₃ : a ≤ C • p)
    (h₄ : b ≤ C • p) : F.n f g x y ≤ F.n a b x y+ε*(2*C+ε)*F.n p p x y := by
  have q₁ := (S.linear_n g x y hg).close hf ha hp hε h₁
  have q₂ := (S.n_right (x := x) (y := y) ha).close hg hb hp hε h₂
  have q₃ := (S.n_right (x := x) (y := y) hp).close hg hb hp hε h₂
  have q₄ := (S.linear_n p x y hp).scale_le ha hp hC h₃
  have q₅ := (S.n_right (x := x) (y := y) hp).scale_le hb hp hC h₄
  have q₆ := mul_le_mul_of_nonneg_left (q₃.trans (add_le_add_left q₅ _)) hε
  have q₇ := mul_le_mul_of_nonneg_left q₄ hε
  linarith only [q₁,q₂,q₆,q₇]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
