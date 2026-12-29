module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Approx

/-! # Limits of the entries in a fixed coarse block -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open MeasureTheory Filter Recovery.Separation.Transfer
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsFiniteMeasure ρ]
  {A B : Type*} [DecidableEq A] [DecidableEq B]

private theorem flag_mem (a : Ξ → A) (b : Ξ → B) (i : A) (j : B)
    (ha : MemLp (fun x => flag i (a x)) 2 ρ) (hb : MemLp (fun x => flag j (b x)) 2 ρ) :
    MemLp (fun x => flag i (a x) * flag j (b x)) 2 ρ := by
  refine MemLp.of_bound (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable) 1
    (Eventually.of_forall fun x => ?_)
  unfold flag
  split_ifs <;> norm_num

theorem joint_flag {a : Ξ → A} {b : Ξ → B} {P : ℕ → Ξ → A} {Q : ℕ → Ξ → B}
    (i : A) (j : B)
    (ha : Square ρ (fun n x => flag i (P n x)) (fun x => flag i (a x)))
    (hb : Square ρ (fun n x => flag j (Q n x)) (fun x => flag j (b x))) :
    Square ρ (fun n x => flag i (P n x) * flag j (Q n x))
      (fun x => flag i (a x) * flag j (b x)) := by
  refine ⟨flag_mem a b i j ha.fixed hb.fixed,
    fun n => flag_mem (P n) (Q n) i j (ha.varying n) (hb.varying n), ?_⟩
  convert (ha.product hb).2 using 1
  funext n
  congr 1
  funext x
  unfold flag
  split_ifs <;> norm_num [*]

theorem labelled_moment {a : Ξ → A} {b : Ξ → B} {P : ℕ → Ξ → A} {Q : ℕ → Ξ → B}
    {H : Ξ → ℝ} {Hn : ℕ → Ξ → ℝ} (hH : Square ρ Hn H) (i : A) (j : B)
    (ha : Square ρ (fun n x => flag i (P n x)) (fun x => flag i (a x)))
    (hb : Square ρ (fun n x => flag j (Q n x)) (fun x => flag j (b x))) :
    Tendsto (fun n => ∫ x, Hn n x * (flag i (P n x) * flag j (Q n x)) ∂ρ)
      atTop (𝓝 (∫ x, H x * (flag i (a x) * flag j (b x)) ∂ρ)) := by
  have hF := joint_flag i j ha hb
  have hdiff := (hH.product hF).2
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hdiff
  have hi₁ : Integrable (fun x => Hn n x * (flag i (P n x) * flag j (Q n x))) ρ :=
    (hH.varying n).integrable_mul (hF.varying n)
  have hi₂ : Integrable (fun x => H x * (flag i (a x) * flag j (b x))) ρ :=
    hH.fixed.integrable_mul hF.fixed
  rw [Real.norm_eq_abs, ← integral_sub hi₁ hi₂]
  exact abs_integral_le_integral_abs

variable {Ω : Type*} [m : MeasurableSpace Ω] {m₁ m₂ : MeasurableSpace Ω}
  {μ : @Measure Ω m} {G : Ξ → Ω}

/-- The coarse entry limit reads the limiting field law directly. -/
theorem labelled_moment_of_map (hG : @MeasurePreserving Ξ Ω _ m G ρ μ) (hm : m₁ ⊔ m₂ ≤ m)
    (a : Label m₁) (b : Label m₂) {H : Ω → ℝ} {Hn : ℕ → Ξ → ℝ}
    (hHm : Measurable[m] H) (hH : Square ρ Hn (H ∘ G))
    {P : ℕ → Ξ → Fin a.size} {Q : ℕ → Ξ → Fin b.size} (i : Fin a.size) (j : Fin b.size)
    (ha : Square ρ (fun n x => flag i (P n x)) (fun x => flag i (a.read (G x))))
    (hb : Square ρ (fun n x => flag j (Q n x)) (fun x => flag j (b.read (G x)))) :
    Tendsto (fun n => ∫ x, Hn n x * (flag i (P n x) * flag j (Q n x)) ∂ρ)
      atTop (𝓝 (∫ x, H x * (flag i (a.read x) * flag j (b.read x)) ∂μ)) := by
  let _ : MeasurableSpace Ω := m
  let F := fun x => H x * (flag i (a.read x) * flag j (b.read x))
  have hF : Measurable[m] F := hHm.mul
    ((a.measurable_eval b fun k => flag i k.1 * flag j k.2).mono hm le_rfl)
  have he := integral_map (μ := ρ) hG.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hG.map_eq] at he
  change Tendsto _ atTop (𝓝 (∫ x, F x ∂μ))
  rw [he]
  exact labelled_moment hH i j ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
