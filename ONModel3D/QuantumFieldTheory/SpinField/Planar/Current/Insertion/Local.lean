module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Single

/-! The positive and negative parts of the locally integrable density give two
finite measures at each position. They include one component label per slot and
no additional mass on coincidences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ENNReal ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed} {n : ℕ}

/-- Split a finite signed density into positive and negative finite measures. -/
theorem split_density {X : Type} [MeasurableSpace X] {ρ : Measure X} {d : X → ℝ}
    (hd : Integrable d ρ) :
    ∃ P Q : Measure X, IsFiniteMeasure P ∧ IsFiniteMeasure Q ∧ P ≪ ρ ∧ Q ≪ ρ ∧
      ∀ g : X → ℝ, AEStronglyMeasurable g ρ → (∃ C : ℝ, ∀ᵐ x ∂ρ, ‖g x‖ ≤ C) →
        (∫ x, g x ∂P) - (∫ x, g x ∂Q) = ∫ x, d x * g x ∂ρ := by
  let P := ρ.withDensity fun x => ENNReal.ofReal (d x)
  let Q := ρ.withDensity fun x => ENNReal.ofReal (-d x)
  refine ⟨P, Q, isFiniteMeasure_withDensity_ofReal hd.2,
    isFiniteMeasure_withDensity_ofReal hd.neg.2, withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous _ _, ?_⟩
  rintro g hg ⟨C, hC⟩
  have hm := hd.1.aemeasurable
  have hP : (∫ x, g x ∂P) = ∫ x, max (d x) 0 * g x ∂ρ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have hQ : (∫ x, g x ∂Q) = ∫ x, max (-d x) 0 * g x ∂ρ := by
    have hm' : AEMeasurable (fun x => -d x) ρ := hm.neg
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm'.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have h₁ : Integrable (fun x => max (d x) 0 * g x) ρ := hd.pos_part.mul_bdd hg hC
  have h₂ : Integrable (fun x => max (-d x) 0 * g x) ρ := hd.neg_part.mul_bdd hg hC
  rw [hP, hQ, ← integral_sub h₁ h₂]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change max (d x) 0 * g x - max (-d x) 0 * g x = d x * g x
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

theorem single_measures (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}) :
    HasLocalMeasures (single G) := by
  intro n i p D hD
  let A : Set (Config 2 n) := Set.univ.pi fun _ => D
  have hA : IsCompact A := isCompact_univ_pi fun _ => hD
  let κ : Measure (Fin n → Fin 2) := Measure.count
  let ρ := ((volume : Measure (Config 2 n)).restrict A).prod κ
  let d : Config 2 n × (Fin n → Fin 2) → ℝ := fun w => flow G (axis i) w.2 p w.1
  have hslice (l : Fin n → Fin 2) : IntegrableOn (flow G (axis i) l p) A :=
    (flow_local hν hS h hs hg (axis_radius i) l p).integrableOn_isCompact hA
  have hfin : IsFiniteMeasure ((volume : Measure (Config 2 n)).restrict A) :=
    isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  have hd : Integrable d ρ := by
    have he : d = fun w => ∑ l, flow G (axis i) l p w.1 * if w.2 = l then 1 else 0 := by
      funext w
      simp [d]
    rw [he]
    refine integrable_finsetSum _ fun l _ => (hslice l).mul_prod (ν := κ)
      (g := fun a => if a = l then (1 : ℝ) else 0) (.of_finite)
  obtain ⟨P, Q, hP, hQ, _, _, hint⟩ := split_density hd
  refine ⟨P, Q, hP, hQ, fun f hf => ?_⟩
  let g : Config 2 n × (Fin n → Fin 2) → ℝ := fun w => tests f w.2 w.1
  have hc (k : Fin n) : HasCompactSupport ⇑(f k) :=
    hD.of_isClosed_subset (isClosed_tsupport _) (hf k)
  have hgm : Measurable g :=
    measurable_from_prod_countable_left fun l => (tests_smooth f l).continuous.measurable
  have hb : ∃ C : ℝ, ∀ᵐ w ∂ρ, ‖g w‖ ≤ C := by
    choose C hC using fun l => (tests_compact hc l).exists_bound_of_continuous
      (tests_smooth f l).continuous
    refine ⟨∑ l, |C l|, .of_forall fun w => ?_⟩
    exact ((hC w.2 w.1).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun l => |C l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ w.2))
  have hdg : Integrable (fun w => d w * g w) ρ := by
    obtain ⟨C, hC⟩ := hb
    exact hd.mul_bdd hgm.aestronglyMeasurable hC
  change single G n i f p = (∫ w, g w ∂P) - ∫ w, g w ∂Q
  rw [hint g hgm.aestronglyMeasurable hb, integral_prod _ hdg]
  have hz (l : Fin n → Fin 2) (x : Config 2 n) (hx : x ∉ A) : tests f l x = 0 := by
    have hn : ¬∀ k, x k ∈ D := fun ha => hx fun k _ => ha k
    obtain ⟨k, hk⟩ := not_forall.mp hn
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [image_eq_zero_of_notMem_tsupport fun ht => hk (hf k ht)]
    rfl
  have ht (x : Config 2 n) : (∫ l, d (x, l) * g (x, l) ∂κ) =
      ∑ l, flow G (axis i) l p x * tests f l x := by
    rw [integral_fintype .of_finite]
    simp [κ, d, g, measureReal_def]
  simp only [ht]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    Finset.sum_eq_zero fun l _ => by rw [hz l x hx, mul_zero]).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
