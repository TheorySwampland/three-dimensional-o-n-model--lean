module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Spending

/-! The orbit-invariant score is the normalized angular derivative of the flow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

open LayerBridge.Capacity (mean_add mean_sub mean_const_mul mean_mono mean_const
  mean_le abs_mean_le)

theorem rise_eq (J : V → V → ℝ) (ℓ f a : V → ℝ) (i : V) :
    rise J f (fun j => a j * reading J ℓ f a j) i = climb J ℓ f i a / mass J ℓ a := by
  simp only [rise,climb,reading,add_div, Finset.sum_div, mul_div_assoc,
    div_self (mass_pos (J := J) (ℓ := ℓ) a).ne',mul_one]

theorem drift_eq (J : V → V → ℝ) (ℓ q f e ρ t : V → ℝ) (i : V) :
    drift J f e
      (fun j => first ρ t j * reading J ℓ f (first ρ t) j)
      (fun j => second ρ t j * reading J q e (second ρ t) j) i *
      angleWeight J ℓ q ρ t = -flowSlope J ℓ q f e ρ i t := by
  rw [drift,rise_eq,rise_eq]
  unfold angleWeight flowSlope reading
  have hi := (mass_pos (J := J) (ℓ := ℓ) (first ρ t)).ne'
  have hj := (mass_pos (J := J) (ℓ := q) (second ρ t)).ne'
  field_simp
  ring

omit [Fintype V] [DecidableEq V] in
theorem points_p (E : Axes N) (σ : V → Spin N) (t : V → ℝ) :
    along E.p (vectors (E.points σ t)) = first (E.radii σ) t :=
  funext fun _ => E.p_join _ _ _

omit [Fintype V] [DecidableEq V] in
theorem points_q (E : Axes N) (σ : V → Spin N) (t : V → ℝ) :
    along E.q (vectors (E.points σ t)) = second (E.radii σ) t :=
  funext fun _ => E.q_join _ _ _

theorem score_angle (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (f : V → ℝ) (i : V) (σ : V → Spin N) (t : V → ℝ) :
    score J H E f i (E.points σ t) *
      angleWeight J (along E.p H) (along E.q H) (E.radii σ) t =
      -flowSlope J (along E.p H) (along E.q H) f (along E.q H) (E.radii σ) i t := by
  simp only [score,endpoint_eq, points_p,points_q]
  exact drift_eq _ _ _ _ _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
