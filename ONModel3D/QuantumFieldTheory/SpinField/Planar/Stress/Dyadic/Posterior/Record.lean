module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Information

/-! Project the posterior to the two local signals and velocities before comparing it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {i : I} {b : Axis}


open StatisticalMechanics.Directional
open scoped ProbabilityTheory

variable {U E H : Type} [MeasurableSpace U] [MeasurableSpace E] [MeasurableSpace H]

theorem tvDist_map_le (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : E → H} (hg : Measurable g) :
    tvDist (P.map g) (Q.map g) ≤ tvDist P Q := by
  simpa only [Measure.deterministic_comp_eq_map] using
    tvDist_comp_le (Kernel.deterministic g hg) P Q

/-- Both colors are retained even when a derivative is evaluated in
a single spatial direction. -/
abbrev Record := Fin 2 → ℝ × ℝ

def record (S : I × Fin 2 → Ω → ℝ) (V : I → Axis → Fin 2 → Ω → ℝ)
    (i : I) (b : Axis) (ω : Ω) : Record := fun j => (S (i,j) ω, V i b j ω)

def readScore (y : Fin 2 → ℝ) (r : Record) : ℝ :=
  ∑ j, (y j - (r j).1) * (r j).2

omit [Fintype I] in
theorem measurable_record (hS : ∀ u, Measurable (S u))
    (hV : ∀ k a j, Measurable (V k a j)) (i : I) (b : Axis) :
    Measurable (record S V i b) :=
  Measurable.of_eval fun j => (hS (i,j)).prodMk (hV i b j)

theorem measurable_readScore (y : Fin 2 → ℝ) : Measurable (readScore y) :=
  Finset.measurable_fun_sum _ fun j _ =>
    (measurable_const.sub (measurable_pi_apply j).fst).mul (measurable_pi_apply j).snd

/-- The base point `u` may specify a realized report and a true
external boundary. Only the local record appears in the output. -/
def records {P : U → ProbabilityMeasure Ω}
    (κ : Kernel U Ω) [IsMarkovKernel κ] (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (i : I) (b : Axis) {p : U → Ω × (I × Fin 2 → ℝ)} (hp : Measurable p) : Kernel U Record :=
  ⟨fun u => image (P u) S (output S (p u)) (record S V i b),
    measurable_image κ hκ hS ((measurable_output hS).comp hp) (F := fun _ => record S V i b)
      ((measurable_record hS hV i b).comp measurable_snd)⟩

variable {P : U → ProbabilityMeasure Ω}
    {κ : Kernel U Ω} [IsMarkovKernel κ] {p : U → Ω × (I × Fin 2 → ℝ)}

instance records_markov (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (i : I) (b : Axis) (hp : Measurable p) :
    IsMarkovKernel (records κ hκ hS hV i b hp) :=
  ⟨fun u => image_probability (P u) hS _ (measurable_record hS hV i b)⟩

theorem scoreLaw_from_records (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (i : I) (b : Axis) (hp : Measurable p) (u : U) :
    scoreLaw (P u) S V i b (p u) =
      ((records κ hκ hS hV i b hp) u).map
        (readScore fun j => output S (p u) (i,j)) :=
  (Measure.map_map (μ := Heat.post (P u).toMeasure (table S) 1 (output S (p u)))
    (measurable_readScore (fun j => output S (p u) (i,j)))
    (measurable_record hS hV i b)).symm

open InformationTheory

/-- Retaining both local signals and their velocities supplies an
information bound on the score, without revealing the exterior spins. -/
theorem score_variation_le {J : Type} [Fintype J]
    {T : J × Fin 2 → Ω → ℝ} {W : J → Axis → Fin 2 → Ω → ℝ}
    {ρ : Measure U} [IsProbabilityMeasure ρ]
    {P' : U → ProbabilityMeasure Ω}
    {η : Kernel U Ω} [IsMarkovKernel η] {q : U → Ω × (J × Fin 2 → ℝ)}
    (hκ : ∀ u, κ u = (P u).toMeasure) (hη : ∀ u, η u = (P' u).toMeasure)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ k a j, Measurable (W k a j))
    (i : I) (j : J) (b : Axis) (hp : Measurable p) (hq : Measurable q)
    (he : ∀ᵐ u ∂ρ, ∀ c, output S (p u) (i,c) = output T (q u) (j,c))
    {d : ℝ} (hd : 0 ≤ d)
    (hk : klDiv (ρ ⊗ₘ records κ hκ hS hV i b hp) (ρ ⊗ₘ records η hη hT hW j b hq) ≤
      ENNReal.ofReal (d^2 / 2)) :
    (∫ u, tvDist (scoreLaw (P u) S V i b (p u))
      (scoreLaw (P' u) T W j b (q u)) ∂ρ) ≤ d := by
  have ht := Gap.Report.variation_test (records κ hκ hS hV i b hp) (records η hη hT hW j b hq)
  refine (integral_mono_of_nonneg (.of_forall fun _ => tvDist_nonneg) (ht.integrable ρ)
    ?_).trans (conditional_variation_le hd hk)
  filter_upwards [he] with u hu
  rw [scoreLaw_from_records (P := P) (κ := κ) (p := p) hκ hS hV i b hp u,
    scoreLaw_from_records (P := P') (κ := η) (p := q) hη hT hW j b hq u,
    show (fun c => output S (p u) (i,c)) = (fun c => output T (q u) (j,c))
      from funext hu]
  exact tvDist_map_le _ _ (measurable_readScore _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
