module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Center

/-! Spin rotation and the matching rotation of Gaussian means leave the full base density invariant. Both mesh laws follow by fixing the noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} (G : Graph N V E)

theorem mean_true (θ : ℝ) (q : Base N V E) (e : E) :
    G.μ (turn G θ q).1 (e,true) =
      (cos θ : ℂ) * G.μ q.1 (e,true) - (sin θ : ℂ) * G.μ q.1 (e,false) := by
  simp only [Stream.Graph.μ, A_true]
  ring

theorem mean_false (θ : ℝ) (q : Base N V E) (e : E) :
    G.μ (turn G θ q).1 (e,false) =
      (sin θ : ℂ) * G.μ q.1 (e,true) + (cos θ : ℂ) * G.μ q.1 (e,false) := by
  simp only [Stream.Graph.μ, A_false]
  ring

theorem centered_pair (θ : ℝ) (q : Base N V E) (e : E) :
    ‖(turn G θ q).2 (e,true) - G.μ (turn G θ q).1 (e,true)‖ ^ 2 +
      ‖(turn G θ q).2 (e,false) - G.μ (turn G θ q).1 (e,false)‖ ^ 2 =
    ‖q.2 (e,true) - G.μ q.1 (e,true)‖ ^ 2 + ‖q.2 (e,false) - G.μ q.1 (e,false)‖ ^ 2 := by
  rw [C_true, C_false, mean_true, mean_false, sub_sub_sub_comm, ← mul_sub, ← mul_sub,
    add_sub_add_comm, ← mul_sub, ← mul_sub, norm_pair]

theorem pdf_pair (θ : ℝ) (q : Base N V E) (e : E) :
    (∏ p, Normal.pdf G.β (G.μ (turn G θ q).1 (e,p)) ((turn G θ q).2 (e,p))) =
      ∏ p, Normal.pdf G.β (G.μ q.1 (e,p)) (q.2 (e,p)) := by
  simp only [Fintype.prod_bool, Normal.pdf]
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _), ← Real.exp_add,
    ← Real.exp_add, ← add_div, ← add_div, ← neg_add, ← neg_add, centered_pair]

variable [Fintype V] [Fintype E]

theorem density_turn (θ : ℝ) (q : Base N V E) :
    G.density (turn G θ q) = G.density q := by
  have hh : G.H (turn G θ q).1 = G.H q.1 := exchange_swing G θ q.1
  rw [Stream.Graph.density, Stream.Graph.density, hh, Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  exact congrArg (_ * ·) (prod_congr rfl fun e _ => pdf_pair G θ q e)

theorem reference_preserving (θ : ℝ) :
    MeasurePreserving (turn G θ) (Stream.reference N V E) (Stream.reference N V E) :=
  (swing_preserving G θ).prod (centers_preserving θ)

theorem turn_preserving (θ : ℝ) : MeasurePreserving (turn G θ) G.pool G.pool := by
  rw [G.pool_eq]
  exact Normal.preserving_density (reference_preserving G θ)
    G.continuous_density.measurable.ennreal_ofReal fun q =>
      congrArg ENNReal.ofReal (density_turn G θ q).symm

theorem world_preserving (θ : ℝ) (m : ℕ) (Δ : ℝ) :
    MeasurePreserving (world G θ) (G.law m Δ) (G.law m Δ) :=
  (turn_preserving G θ).prod (MeasurePreserving.id (Mesh.law m (Index E) Δ))

theorem snapshot_preserving (θ s : ℝ) :
    MeasurePreserving (snapshot G θ) (G.snap s) (G.snap s) :=
  (turn_preserving G θ).prod (MeasurePreserving.id (Mesh.step (Index E) s))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end
