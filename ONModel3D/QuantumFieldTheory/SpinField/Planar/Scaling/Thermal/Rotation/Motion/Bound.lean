module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Growth
import NonzeroQFT.OSEnvelope

/-! The joint Schwartz seminorm estimate is uniform in temperature.
Apply it to the difference of two tensor products before removing the
spatial cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open OrderedPhase.Flat (mixedMoment_component exists_continuous_tensor)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (growthSeminorm_le_schwartzSeminorm)
open scoped Topology

private theorem uniform_joint (n : ℕ) :
    ∃ b : Test 2 n → ℝ, Continuous b ∧ b 0 = 0 ∧
      ∀ (β : Band) (j : ℕ) S (l : Fin n → Fin (2 : ℕ+)) f,
        ‖jointSum (XY.freeState β) (Decay.Flat.mesh j) S l f‖ ≤ b f := by
  let p := n * 4
  let q : Seminorm ℂ (Test 2 n) :=
    (Finset.Iic (p,p)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)
  let C := Real.sqrt (1 + (n : ℝ) * ((2 : ℕ) + (1 : ℝ))) ^ p
  have hq : Continuous q :=
    (schwartz_withSeminorms ℂ (Config 2 n) ℂ).continuous_finsetSup_seminorm _
  refine ⟨fun f => growthConstant * (n.factorial : ℝ)^2 * (C * (2^p * q f)),
    ((hq.const_mul _).const_mul _).const_mul _, by simp, ?_⟩
  intro β j S l f
  have h := input β
  exact (norm_jointSum_le h.reflected.stationary h.positive h.pressure _ _ l f).trans
    (mul_le_mul_of_nonneg_left (growthSeminorm_le_schwartzSeminorm p f)
      (mul_nonneg growthConstant_pos.le (sq_nonneg _)))

private theorem tensor_limit (β : Band) (j : ℕ) {n : ℕ}
    (l : Fin n → Fin (2 : ℕ+)) (f : Fin n → RealTest) (t : Test 2 n)
    (he : ∀ x, t x = (∏ i, f i (x i) : ℝ)) :
    Tendsto (fun S => jointSum (XY.freeState β) (Decay.Flat.mesh j) S l t) atTop
      (𝓝 (mixedMoment (row β j) (fun i => componentTest (l i) (f i)) : ℂ)) := by
  have hF := isLatticeField (N := 2) (varianceUnit _ (input β).positive.twoPoint_nonneg)
  rw [row, hF.mixedMoment_map]
  simp_rw [jointSum_tensor _ _ _ l f t he]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_cutoff_product hF _ l f)

/-- A continuous bound for the change in an entire word, valid for
every moving row. It vanishes on the diagonal. -/
theorem moment_bound (n : ℕ) :
    ∃ b : (Fin n → SpinTest 2) → (Fin n → SpinTest 2) → ℝ,
      (∀ g, Continuous (fun f => b f g)) ∧ (∀ g, b g g = 0) ∧
      ∀ β j f g, ‖mixedMoment (row β j) f - mixedMoment (row β j) g‖ ≤ b f g := by
  obtain ⟨B, hB, hz, hb⟩ := uniform_joint n
  obtain ⟨T, hT, ht⟩ := exists_continuous_tensor n
  let F (l : Fin n → Fin (2 : ℕ+)) (f : Fin n → SpinTest 2) :=
    fun i => projectTest (l i) (f i)
  have hF (l) : Continuous (F l) :=
    continuous_pi fun i => (projectTest (l i)).continuous.comp (continuous_apply i)
  refine ⟨fun f g => ∑ l, B (T (F l f) - T (F l g)),
    fun g => continuous_finsetSum _ fun l _ =>
      hB.comp ((hT.comp (hF l)).sub continuous_const), fun g => by simp [hz], ?_⟩
  intro β j f g
  have hi (l : Fin n → Fin (2 : ℕ+)) (u : Fin n → RealTest) :
      Integrable (fun ω : Field 2 => ∏ i, ω (componentTest (l i) (u i))) (row β j).toMeasure :=
    (isLatticeField _).integrable _ _ (OrderedPhase.continuous_product _)
  rw [mixedMoment_component hi f, mixedMoment_component hi g, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun l _ => ?_
  have hd := ((tensor_limit β j l (F l f) _ (ht _)).sub
    (tensor_limit β j l (F l g) _ (ht _))).norm
  rw [← Complex.ofReal_sub, Complex.norm_real] at hd
  refine le_of_tendsto' hd fun S => ?_
  rw [← map_sub]
  exact hb β j S l _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
