module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Rate

/-! A prescribed finite dose is divided into equal pieces. The stack
distribution and all auxiliary radii may depend on the number of pieces.
Each error bound uses only the fixed total budget. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter
open Collision.Ring (Stack)
open scoped Topology

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ}
  {Δ α γ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {e : Bool} {k : ℕ}

theorem euler (h : Input ν X z μ Δ) (hu : UnitCovariance μ Δ)
    (hb : CollisionLaw μ Δ b) (hr : Rates ν z Δ b e k α γ)
    (Q : Budget ν z Δ) (A : Band) (d : ℕ) (v : ℝ × ℝ) (T : ℝ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ S : Stack, Fits Q A S → Q.M * |T| + S.total Q.M ≤ Q.T →
      ∃ D : Ensemble, Result Q A S D e k d v
        (Terminal.Matrix.euler (xRate e α) (yRate e α) T v n) (err n) (Q.M * |T|) := by
  refine ⟨_,error_limit T (cost Q A (k+k+2+d)) v,?_⟩
  filter_upwards [steps (T := T) Q.capacity.1] with n hn S hs hT
  rw [← hn.2.2] at hT ⊢
  exact evolve hs h hu hb hr d n v (sq_pos_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn.1))) hn.2.1 hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
