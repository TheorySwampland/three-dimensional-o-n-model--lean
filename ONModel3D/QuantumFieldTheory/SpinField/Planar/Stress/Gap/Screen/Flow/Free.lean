module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Conditional

/-!
# Monotonicity of the free phase ratio under enlargement of the volume

Both endpoints of each tested bond must be present in the smaller
volume. Edges absent from either free graph are assigned zero weight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

def freeRatio (Λ : Finset Site) (S : Finset LatticeBond) (d : LatticeBond → ℝ)
    (t : ℝ) : ℝ :=
  ∫ σ, ratio S d t σ ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure

theorem charge_consistent (h : Λ ⊆ Ω) (σ : SpinConfiguration 2) (η : Pattern 2 Ω)
    {e : LatticeBond} (he : e.1 ∈ Λ ∧ target e ∈ Λ) :
    charge (fillRegion Λ σ (Finset.restrict₂ (π := fun _ => Spin 2) h η)) e =
      charge (fillRegion Ω σ η) e := by
  simp only [charge, fillRegion, dite_eq_left he.1, dite_eq_left he.2, dite_eq_left (h he.1),
    dite_eq_left (h he.2)]
  rfl

theorem freeRatio_eq (h : Λ ⊆ Ω) (hi : ∀ e ∈ S, e.1 ∈ Λ ∧ target e ∈ Λ)
    (d : LatticeBond → ℝ) (t : ℝ) :
    freeRatio Λ S d t =
      XY.partition (XY.bondCharge Ω) (XY.freeCoupling betaChi Λ Ω) (turn (XY.cut S d Ω) t) /
        XY.partition (XY.bondCharge Ω) (XY.freeCoupling betaChi Λ Ω) 1 := by
  let q := XY.bondCharge Ω
  let A := XY.freeCoupling betaChi Λ Ω
  let F : C(SpinConfiguration 2, ℝ) := ⟨_, continuous_ratio S d t⟩
  let W := QFTModel.ONModel3D.weight (N := 2) betaChi Λ 0
  let f (η : Pattern 2 Λ) := F (fillRegion Λ (exterior 0) η) * W η
  have hc : Continuous W := continuous_weight _ _ _
  have hf : Continuous f := (F.continuous.comp (continuous_fill _ _)).mul hc
  have hS : S ⊆ incidentBonds Ω := fun e he => mem_incident.mpr (.inl (h (hi e he).1))
  have he (u : ↥(incidentBonds Ω) → Circle) :=
    (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding
      (XY.angleWeight q A u)
  have hu (η : Pattern 2 Ω) :
      f (Finset.restrict₂ (π := fun _ => Spin 2) h η) =
        XY.angleWeight q A (turn (XY.cut S d Ω) t) (XY.points ↥Ω η) := by
    dsimp only [f, F, ContinuousMap.coe_mk, W]
    rw [XY.free_weight, ← one_mul (turn _ _)]
    refine turn_weight hS d t _ ?_
    intro e he
    obtain ⟨ha, hb⟩ := hi e.val he
    refine ⟨ite_eq_left ⟨ha,hb⟩, ?_⟩
    rw [charge_consistent h _ η ⟨ha,hb⟩, charge_fill Ω e]
    simp only [XY.bondPhase, XY.outside, ite_eq_left (h ha), ite_eq_left (h hb),
      div_self', Pi.one_apply]
  change (∫ σ, F σ ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure) = _
  rw [integral_volumeLaw]
  change (∫ η, f η ∂reference 2 Λ) / (∫ η, W η ∂reference 2 Λ) = _
  rw [← XY.integral_restrict_reference h hf,
    ← XY.integral_restrict_reference h hc, XY.partition, XY.partition, ← he, ← he]
  simp only [hu, W, XY.free_weight, q, A]

theorem freeRatio_mono (h : Λ ⊆ Ω) (hi : ∀ e ∈ S, e.1 ∈ Λ ∧ target e ∈ Λ)
    (d : LatticeBond → ℝ) (t : ℝ) :
    freeRatio Ω S d t ≤ freeRatio Λ S d t := by
  have hp := NonGaussian.Threshold.betaChi_pos.le
  rw [freeRatio_eq (Finset.Subset.refl Ω) (fun e he => ⟨h (hi e he).1, h (hi e he).2⟩),
    freeRatio_eq h hi, div_le_div_iff₀ (XY.partition_pos _ _ _) (XY.partition_pos _ _ _)]
  exact (LayerBridge.Twist.partition_ratio _ (XY.freeCoupling_nonneg hp Λ Ω)
    (XY.freeCoupling_le hp le_rfl h) _).trans_eq (mul_comm _ _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
