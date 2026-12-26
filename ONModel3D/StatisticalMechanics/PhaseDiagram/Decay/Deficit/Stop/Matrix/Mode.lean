module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.List
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Factor

/-! The three moment estimates for a rectangle, written with a common index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open Report Finset


variable {Ω : Type} [Fintype Ω] {R K : ℕ} {p δ B C ε a : ℝ}

/-- Left, right and simultaneous strong marks. -/
inductive Mode where
  | left
  | right
  | both

namespace Mode

def order (p : ℝ) : Mode → ℝ
  | .left | .right => p
  | .both => p/2

def size (δ B : ℝ) (I I' : Mark R) : Mode → ℝ
  | .left => B * I.size^δ * I'.size^(δ/2)
  | .right => B * I.size^(δ/2) * I'.size^δ
  | .both => B^2 * I.size^δ * I'.size^δ

theorem size_pos (hB : 0 < B) (δ : ℝ) (I I' : Mark R) (b : Mode) : 0 < b.size δ B I I' := by
  have := I.size_pos
  have := I'.size_pos
  cases b <;> simp only [size] <;> positivity

theorem lower (hp : 2 ≤ p) (b : Mode) : 1 ≤ b.order p := by
  cases b <;> simp only [order] <;> linarith

theorem of_two {X : Ω → ℝ} {T : Schatten.Tree Ω} {I I' : Mark R}
    (h : Two T p δ B C I I' X) (b : Mode) :
    T.moment (b.order p) X ≤ C * b.size δ B I I' := by
  cases b <;> simp only [order,size,← mul_assoc]
  exacts [h.left,h.right,h.both]

end Mode

namespace Price

variable {X : Price K R} {hp : 0 < p} {ha : 0 < a} {T : Schatten.Tree (Record K)}

theorem diagonal (h : (X.tests hp δ ha).Bounded T B) (I : Mark R) :
    T.moment p (X.diag I) ≤ B * I.size^δ := by
  have h₁ : T.moment p (X.diag I) ≤ B^1 * (width δ I * width δ I) := h (.inl I)
  rwa [width_mul,pow_one] at h₁

theorem strong (h : (X.tests hp δ ha).Bounded T B) (I I' : Mark R)
    (hw : ∀ ξ, X.heat I I' ξ ≤ width δ I * width δ I') :
    Two T p δ B 1 I I' (X.heat I I') := by
  have hl : T.moment p (X.heat I I') ≤ B^1 * (width δ I * (width δ I * width δ I')) :=
    h (.inr (.inl (I,I')))
  have hr : T.moment p (X.heat I I') ≤ B^1 * (width δ I' * (width δ I * width δ I')) :=
    h (.inr (.inr (.inl (I,I'))))
  have hb : T.moment (p/2) (X.heat I I') ≤
      B^2 * (width δ I * width δ I' * (width δ I * width δ I')) :=
    h (.inr (.inr (.inr (.inl (I,I')))))
  refine ⟨X.heat_nonneg I I',fun ξ => by rw [one_mul]; exact hw ξ,
    hl.trans_eq ?_,hr.trans_eq ?_,hb.trans_eq ?_⟩
  · rw [← width_mul δ I]
    unfold width
    ring
  · rw [← width_mul δ I']
    unfold width
    ring
  · rw [← width_mul δ I,← width_mul δ I']
    ring

theorem better (hB : 1 ≤ B) (hp : 0 < p) (ha : 0 < a)
    (hd : ∀ I, T.moment p (X.diag I) ≤ ε * B * I.size^δ)
    (hh : ∀ I I' (b : Mode), T.moment (b.order p) (X.heat I I') ≤ ε * b.size δ B I I')
    (hb : T.moment 1 X.bad ≤ ε*a) (hε : 0 ≤ ε) :
    (X.tests hp δ ha).Better T B ε := by
  rintro (I | ⟨I,I'⟩ | ⟨I,I'⟩ | ⟨I,I'⟩ | ⟨⟩)
  · change T.moment p (X.diag I) ≤ ε * B^1 * (width δ I * width δ I)
    rw [pow_one,width_mul]
    exact hd I
  · change T.moment p (X.heat I I') ≤ ε * B^1 * (width δ I * (width δ I * width δ I'))
    refine (hh I I' .left).trans_eq ?_
    rw [Mode.size,← width_mul δ I]
    unfold width
    ring
  · change T.moment p (X.heat I I') ≤ ε * B^1 * (width δ I' * (width δ I * width δ I'))
    refine (hh I I' .right).trans_eq ?_
    rw [Mode.size,← width_mul δ I']
    unfold width
    ring
  · change T.moment (p/2) (X.heat I I') ≤
      ε * B^2 * (width δ I * width δ I' * (width δ I * width δ I'))
    refine (hh I I' .both).trans_eq ?_
    rw [Mode.size,← width_mul δ I,← width_mul δ I']
    ring
  · change T.moment 1 X.bad ≤ ε * B^1 * (1*a)
    rw [pow_one,one_mul]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε hB) ha.le)

end Price

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
