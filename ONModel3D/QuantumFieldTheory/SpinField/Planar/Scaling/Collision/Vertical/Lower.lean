module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Definition

/-! The true vertical mark and its two possible transfers are read
against the same exterior. The bound is uniform over the choice of
the exterior, including its signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter
open Cloud (spot power)
open Collision.Lower (Lowers mix spread)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ c ε m n : ℝ} {b : ℕ → ℝ} {i j : ℕ}

theorem transfer (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hc : 0 < c)
    (hi : Lowers ν z Δ c i m) (hj : Lowers ν z Δ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |f (Cloud.raise (mix Δ p.1 p.2) (power (spot 0 p.2) i j)) -
        f (target (spot 0 p.2) i j m n)| ≤ ε := by
  have hq : 0 < ε/4 := by positivity
  filter_upwards [split_error h hg hu hb hc false i j K hq,
    split_error h hg hu hb hc true j i K hq, reduced_error h hg hb hc false i j hi K hq,
    reduced_error h hg hb hc true j i hj K hq] with p h₁ h₂ h₃ h₄ f hf
  have ha := abs_le.mp (h₁ f hf)
  have hb' := abs_le.mp (h₂ f hf)
  have he := abs_le.mp (h₃ f hf)
  have hd := abs_le.mp (h₄ f hf)
  have ht := raise_split f (spot 0 p.2) (mix Δ p.1 p.2) i j
  simp only [core,Bool.false_eq_true,↓reduceIte] at he hd
  rw [target,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_le]
  constructor <;> linarith only [ht,ha,hb',he,hd]

theorem mark_transfer (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hc : 0 < c)
    (hi : Lowers ν z Δ c i m) (hj : Lowers ν z Δ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |Lower.mean p.1 (fun r => f (marked false Δ r p.2 i j)) -
        f (target (spot 0 p.2) i j m n)| ≤ ε := by
  filter_upwards [transfer h hg hu hb hc hi hj K hε] with p ht f hf
  have ha := ht f hf
  rw [raise_mix] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
