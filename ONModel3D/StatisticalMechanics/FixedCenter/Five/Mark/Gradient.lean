module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Gradient

/-! A measurable choice of raised sites keeps the clipped angular slope measurable.
The box gives one bound valid for every choice of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark

open MeasureTheory Finset
open Amplify (G)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b H : ℝ} {d : V → ℝ} {ν : Measure (V → ℝ)}
  {B : (V → ℝ) → Finset V} {g : (V → ℝ) → V → ℝ}

theorem measurable_G (hn : Network u v J D) (y : E → ℝ) (_hb : 0 < b) (d : V → ℝ)
    (hB : Measurable B) : Measurable (fun w => G u v J y b d (B w) w) := by
  have hm : Measurable (fun p : (V → ℝ) × Finset V => G u v J y b d p.2 p.1) :=
    measurable_from_prod_countable_left fun A =>
      measurable_pi_iff.mpr fun i => (Amplify.continuous_G hn y b d A i).measurable
  exact hm.comp (measurable_id.prodMk hB)

theorem bounded_G (hn : Network u v J D) (y : E → ℝ) (b : ℝ) (d : V → ℝ) :
    ∃ C : ℝ, ∀ w ∈ Set.Icc 0 d, ∀ A : Finset V, ∀ i, |G u v J y b d A w i| ≤ C := by
  have hc : Continuous (fun w => ∑ A : Finset V, ∑ i, |G u v J y b d A w i|) :=
    continuous_finsetSum _ fun A _ => continuous_finsetSum _ fun i _ =>
      (Amplify.continuous_G hn y b d A i).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := d)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun w hw A i => ?_⟩
  have h := hC w hw
  rw [Real.norm_eq_abs] at h
  refine le_trans ?_ ((le_abs_self _).trans h)
  exact (single_le_sum (f := fun j => |G u v J y b d A w j|) (fun _ _ => abs_nonneg _)
    (mem_univ i)).trans (single_le_sum (f := fun T => ∑ j, |G u v J y b d T w j|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ A))

theorem ae_G_nonneg (hn : Network u v J D) (y : E → ℝ) (hb : 0 < b)
    (hν : ∀ᵐ w ∂ν, w ∈ Set.Icc 0 d) (B : (V → ℝ) → Finset V) :
    ∀ᵐ w ∂ν, 0 ≤ G u v J y b d (B w) w :=
  hν.mono fun w hw i => Amplify.G_nonneg hn y hb (B w) hw i

variable [IsFiniteMeasure ν]

theorem integrable_G (hn : Network u v J D) (y : E → ℝ) (hb : 0 < b)
    (hν : ∀ᵐ w ∂ν, w ∈ Set.Icc 0 d) (hB : Measurable B) (i : V) :
    Integrable (fun w => G u v J y b d (B w) w i) ν := by
  obtain ⟨C, hC⟩ := bounded_G hn y b d
  refine Integrable.of_bound ((measurable_pi_apply i).comp
    (measurable_G hn y hb d hB)).aestronglyMeasurable C ?_
  exact hν.mono fun w hw => by rw [Real.norm_eq_abs]; exact hC w hw (B w) i

theorem integrable_pairing (hn : Network u v J D) (y : E → ℝ) (hb : 0 < b)
    (hν : ∀ᵐ w ∂ν, w ∈ Set.Icc 0 d) (hB : Measurable B) (hv : Measurable g)
    (hG : ∀ w i, |g w i| ≤ H) :
    Integrable (fun w => ∑ i, G u v J y b d (B w) w i * g w i) ν := by
  refine integrable_finsetSum _ fun i _ => (integrable_G hn y hb hν hB i).mul_bdd
    ((measurable_pi_apply i).comp hv).aestronglyMeasurable (c := H) ?_
  exact Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hG w i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark
end
