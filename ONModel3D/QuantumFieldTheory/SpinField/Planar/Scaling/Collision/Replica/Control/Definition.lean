module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Mass

/-! Units for charged end points. A pair on the same ring can exceed
the product of the two units. Only one such factor per integrated
pair is allowed, and its weighted row is used in place of a supremum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge

structure Units (I : Type) where
  a : I → ℝ
  b : I → ℝ
  H : I → I → ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  one : ∀ i j, 1 ≤ H i j

variable {I E : Type}

def Units.swap (R : Units I) : Units I :=
  ⟨R.b, R.a, fun i j => R.H j i, R.hb, R.ha, fun i j => R.one j i⟩

theorem Units.nonneg (R : Units I) (i j : I) : 0 ≤ R.H i j := zero_le_one.trans (R.one i j)

variable [Fintype I]

def Units.value (R : Units I) (p n s t : I → ℕ) : ℝ :=
  Weight.prod R.a p * Weight.prod R.b n * Weight.prod R.b s * Weight.prod R.a t

def Units.rate (R : Units I) (v : I → ℝ) (i : I) := v i * R.a i * R.b i

structure Units.Rows (R : Units I) (v : I → ℝ) (u : ℝ) : Prop where
  total : ∑ i, R.rate v i ≤ u
  right : ∀ i, v i ≠ 0 → ∑ j, R.rate v j * R.H i j ≤ u
  left : ∀ j, v j ≠ 0 → ∑ i, R.rate v i * R.H i j ≤ u

structure Units.Fits (R : Units I) (v w : I → ℝ) (d : ℕ) (p n s t : I → ℕ) : Prop where
  pos : Group.total p + Group.total t ≤ d
  neg : Group.total n + Group.total s ≤ d
  plain : ∀ i j, (p i ≠ 0 ∧ n j ≠ 0) ∨ (t i ≠ 0 ∧ s j ≠ 0) → R.H i j = 1
  source : ∀ i j, p i ≠ 0 ∨ t i ≠ 0 → v j ≠ 0 ∨ w j ≠ 0 → R.H i j = 1
  target : ∀ i j, v i ≠ 0 ∨ w i ≠ 0 → n j ≠ 0 ∨ s j ≠ 0 → R.H i j = 1

/-- Cross-layer external insertions are allowed at the very same site.
The first vertical jump must go through one of the two fields. -/
def Units.Clean (R : Units I) (v w : I → ℝ) (i j : I) : Prop :=
  ∀ k, v k ≠ 0 ∨ w k ≠ 0 → R.H i k = 1 ∧ R.H k j = 1

variable [Fintype E]

structure Control (g : Graph I E) (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (R : Units I) (L u : ℝ) : Prop where
  outer : R.Rows v L
  inner : R.Rows w u
  apart : ∀ i j, v i ≠ 0 → w j ≠ 0 → R.H i j = 1
  reverse : ∀ i j, w i ≠ 0 → v j ≠ 0 → R.H i j = 1
  base : ∀ i j, response g 1 i j ≤ R.a i * R.b j * R.H i j
  both : ∀ i j, response (double g (v+w) (add_nonneg hv hw)) 1 i j ≤
    R.a i.2 * R.b j.2 * R.H i.2 j.2
  triple : ∀ i j, response (Star.star g v w hv hw) 1 i j ≤
    R.a i.2 * R.b j.2 * R.H i.2 j.2
  single : ∀ i j, response (double g w hw) 1 i j ≤ R.a i.2 * R.b j.2 * R.H i.2 j.2
  rest : ∀ i j, response (double g v hv) 1 i j ≤ R.a i.2 * R.b j.2 * R.H i.2 j.2
  cross : ∀ i j, w i ≠ 0 → w j ≠ 0 →
    response (double g v hv) 1 (true,i) (false,j) ≤ R.a i * R.b j
  back : ∀ i j, w i ≠ 0 → w j ≠ 0 →
    response (double g v hv) 1 (false,i) (true,j) ≤ R.a i * R.b j
  leaf : ∀ i, w i ≠ 0 →
    response (Star.star g v w hv hw) 1 (none,i) (some true,i) ≤ R.a i * R.b i
  sibling : ∀ i j, w i ≠ 0 → w j ≠ 0 →
    response (Star.star g v w hv hw) 1 (some false,j) (some true,i) ≤ R.a j * R.b i
  sibling_rev : ∀ i j, w i ≠ 0 → w j ≠ 0 →
    response (Star.star g v w hv hw) 1 (some true,i) (some false,j) ≤ R.a i * R.b j
  between : ∀ i j : Bool × I, i.1 ≠ j.1 → R.Clean v w i.2 j.2 →
    response (double g (v+w) (add_nonneg hv hw)) 1 i j ≤ R.a i.2 * R.b j.2
  between_rest : ∀ i j : Bool × I, i.1 ≠ j.1 → R.Clean v w i.2 j.2 →
    response (double g v hv) 1 i j ≤ R.a i.2 * R.b j.2
  between_star : ∀ i j : Star.Node × I, i.1 ≠ j.1 → R.Clean v w i.2 j.2 →
    response (Star.star g v w hv hw) 1 i j ≤ R.a i.2 * R.b j.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
