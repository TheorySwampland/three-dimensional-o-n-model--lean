module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Staged

/-! The averages of the two words over the stair of marks do not see that the middle point is
not at the origin, up to the ratio of the scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L n : ℕ} {k l m : Fin n}

/-- The average of the two-point function with one residue near the origin. -/
theorem sway_expect (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ), Staged q₀ b κ δ ε L n →
      ∀ k l : Fin n, l < k → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
        |∫ q, sway i j ν L ε R (q k) (q l) ∂stair q₀ κ δ n -
          ∫ q, sway i j ν L ε R 0 (q l) ∂stair q₀ κ δ n| ≤ C * δ + η := by
  obtain ⟨C,hC,h1⟩ := posed_link h hij hf
  obtain ⟨K,hK,h2⟩ := dust_shift
  refine ⟨K * C,by positivity,fun q₀ b κ δ ε L n hS k l hkl η hη => ?_⟩
  have hgood := hS.steps.good n
  obtain ⟨M,hM,hu⟩ := sway_uniform h hij hf hS.pos L
  have hrl := hS.steps.rung_pos l
  have hk0 : (k : ℕ) ≠ 0 := by
    have : (l : ℕ) < k := hkl
    omega
  let A (R : ℕ) (p : Space) : ℝ := clip C (sway i j ν L ε R 0 p)
  have hA (R : ℕ) : Measurable (A R) :=
    (measurable_clip C).comp (measurable_sway L ε R measurable_const measurable_id)
  have hA1 (R : ℕ) (p : Space) : |A R p| ≤ C := clip_abs hC.le _
  have mk (k : Fin n) : Measurable fun q : Fin n → Space => q k := measurable_pi_apply k
  have s1 : Tendsto (fun R => ∫ q, (sway i j ν L ε R (q k) (q l) - A R (q l - node R (q k)))
      ∂stair q₀ κ δ n) atTop (𝓝 0) := by
    refine expect_small (S := {q | Stepped q₀ b κ δ q}) (M := M + C) hgood (fun R =>
      (measurable_sway L ε R (mk k) (mk l)).sub ((hA R).comp
        ((mk l).sub ((measurable_node R).comp (mk k))))) ?_ fun q hq => ?_
    · filter_upwards [hu] with R hR q hq
      exact (abs_sub _ _).trans (add_le_add (hR _ _ (hS.wide hq (two_nodup hkl.ne'))) (hA1 R _))
    · have hF := hS.posed hq (two_nodup hkl.ne')
      exact clip_limit (sway_node h hij hf hS.pos hF
        (hq.gap hS.steps hS.pos hS.fine hkl.ne')) (h1 _ _ ε L hS.pos hF)
  have s3 : Tendsto (fun R => ∫ q, (sway i j ν L ε R 0 (q l) - A R (q l)) ∂stair q₀ κ δ n) atTop
      (𝓝 0) := by
    refine expect_small (S := {q | Stepped q₀ b κ δ q}) (M := M + C) hgood (fun R =>
      (measurable_sway L ε R measurable_const (mk l)).sub ((hA R).comp (mk l))) ?_ fun q hq => ?_
    · filter_upwards [hu] with R hR q hq
      exact (abs_sub _ _).trans (add_le_add (hR _ _ (hS.wide hq (origin_nodup l))) (hA1 R _))
    · exact clip_limit (by simp) (h1 _ _ ε L hS.pos (hS.posed hq (origin_nodup l)))
  filter_upwards [s1.abs.eventually_le_const (by rw [abs_zero]; exact (by positivity : 0 < η / 4)),
    s3.abs.eventually_le_const (by rw [abs_zero]; exact (by positivity : 0 < η / 4)),hu,
    eventually_shift (K * C) (rung κ δ l) (by positivity : 0 < η / 4)] with R e1 e3 e4 e5
  have i1 : Integrable (fun q => sway i j ν L ε R (q k) (q l)) (stair q₀ κ δ n) :=
    bounded_integrable (S := {q | Stepped q₀ b κ δ q}) (measurable_sway L ε R (mk k) (mk l)) hgood
      fun q hq => e4 _ _ (hS.wide hq (two_nodup hkl.ne'))
  have i2 : Integrable (fun q => sway i j ν L ε R 0 (q l)) (stair q₀ κ δ n) :=
    bounded_integrable (S := {q | Stepped q₀ b κ δ q}) (measurable_sway L ε R measurable_const (mk l)) hgood
      fun q hq => e4 _ _ (hS.wide hq (origin_nodup l))
  have i3 : Integrable (fun q : Fin n → Space => A R (q l - node R (q k))) (stair q₀ κ δ n) :=
    .of_bound ((hA R).comp ((mk l).sub ((measurable_node R).comp (mk k)))).aestronglyMeasurable C
      (.of_forall fun q => hA1 R _)
  have i4 : Integrable (fun q : Fin n → Space => A R (q l)) (stair q₀ κ δ n) :=
    .of_bound ((hA R).comp (mk l)).aestronglyMeasurable C (.of_forall fun q => hA1 R _)
  rw [integral_sub i1 i3] at e1
  rw [integral_sub i2 i4] at e3
  have s2 := move_first (P := shellLaw q₀ κ δ k) (c := if (l : ℕ) = 0 then q₀ else 0)
    (s := rung κ δ l) (ρ := 2 * rung κ δ k + 2 / R) (M := C) h2 hK.le hrl
    (f := fun w : Space × Space => A R w.1) ((hA R).comp measurable_fst) (fun w => hA1 R _)
    (d := fun w => -node R w) (measurable_node R).neg (by
      filter_upwards [shell_high hS.steps hk0] with y hy
      rw [norm_neg]
      linarith [node_norm e5.1 y])
  have p1 := expect_pair (q₀ := q₀) (κ := κ) (δ := δ) hkl.ne
    (f := fun w => A R (w.1 + -node R w.2)) ((hA R).comp
      (measurable_fst.add ((measurable_node R).comp measurable_snd).neg))
  have p2 := expect_pair (q₀ := q₀) (κ := κ) (δ := δ) hkl.ne (f := fun w => A R w.1)
    ((hA R).comp measurable_fst)
  simp only [← sub_eq_add_neg] at p1 s2
  change |∫ w, A R (w.1 - node R w.2) ∂(shellLaw q₀ κ δ l).prod _ -
    ∫ w, A R w.1 ∂(shellLaw q₀ κ δ l).prod _| ≤ _ at s2
  rw [← p1,← p2] at s2
  have r1 : K * C * ((2 * rung κ δ k + 2 / R) / rung κ δ l) ≤ K * C * δ + η / 4 := by
    have r2 : 2 * rung κ δ k / rung κ δ l ≤ δ := by
      rw [div_le_iff₀ hrl]
      exact hS.steps.rung_le hkl
    rw [add_div,mul_add]
    exact add_le_add (by gcongr) e5.2
  have a1 := abs_le.mp e1
  have a2 := abs_le.mp (s2.trans r1)
  have a3 := abs_le.mp e3
  rw [abs_le]
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
