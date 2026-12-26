module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Linear

/-! The true vertical mark and its two possible transfers are read
against the same exterior. The bound is uniform over the choice of
the exterior, including its signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter
open Cloud (spot power)
open Collision.Lower (mix mixAt)
open Layers (Lowers LowersAt)
open Vertical (Form Bounded core marked markedAt target raise_split raise_mix_at)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ c ε m n : ℝ} {q : Cycle} {i j : ℕ}

theorem transfer_at (h : SelectedAt ν S z μ Γ q) (hc : 0 < c)
    (hi : LowersAt q ν z Γ c i m) (hj : LowersAt q ν z Γ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |f (Cloud.raise (mixAt Γ p.1 p.2) (power (spot 0 p.2) i j)) -
        f (target (spot 0 p.2) i j m n)| ≤ ε := by
  have hq : 0 < ε/4 := by positivity
  filter_upwards [split_error_at h hc false i j K hq,
    split_error_at h hc true j i K hq, reduced_error_at h hc false i j hi K hq,
    reduced_error_at h hc true j i hj K hq] with p h₁ h₂ h₃ h₄ f hf
  have ha := abs_le.mp (h₁ f hf)
  have hb' := abs_le.mp (h₂ f hf)
  have he := abs_le.mp (h₃ f hf)
  have hd := abs_le.mp (h₄ f hf)
  have ht := raise_split f (spot 0 p.2) (mixAt Γ p.1 p.2) i j
  simp only [core,Bool.false_eq_true,↓reduceIte] at he hd
  rw [target,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_le]
  constructor <;> linarith only [ht,ha,hb',he,hd]

theorem mark_transfer_at (h : SelectedAt ν S z μ Γ q) (hc : 0 < c)
    (hi : LowersAt q ν z Γ c i m) (hj : LowersAt q ν z Γ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |Lower.mean p.1 (fun r => f (markedAt false Γ r p.2 i j)) -
        f (target (spot 0 p.2) i j m n)| ≤ ε := by
  filter_upwards [transfer_at h hc hi hj K hε] with p ht f hf
  have ha := ht f hf
  rw [raise_mix_at] at ha
  exact ha

theorem transfer (h : Selected ν S z μ Δ q) (hc : 0 < c)
    (hi : Lowers q ν z Δ c i m) (hj : Lowers q ν z Δ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |f (Cloud.raise (mix Δ p.1 p.2) (power (spot 0 p.2) i j)) -
        f (target (spot 0 p.2) i j m n)| ≤ ε :=
  transfer_at h.general hc hi hj K hε

theorem mark_transfer (h : Selected ν S z μ Δ q) (hc : 0 < c)
    (hi : Lowers q ν z Δ c i m) (hj : Lowers q ν z Δ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |Lower.mean p.1 (fun r => f (marked false Δ r p.2 i j)) -
        f (target (spot 0 p.2) i j m n)| ≤ ε :=
  mark_transfer_at h.general hc hi hj K hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
