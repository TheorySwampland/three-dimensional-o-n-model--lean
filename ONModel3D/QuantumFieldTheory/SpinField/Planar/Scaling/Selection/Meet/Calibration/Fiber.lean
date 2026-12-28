module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Ring

/-! Recover the conditional forecast on a finite last ring from
the original joint moments on its report fibers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open MeasureTheory

variable {Ω I : Type*} {Y : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {v : I → ℝ} {key : Ω → I} {a : ℝ}

omit [IsFiniteMeasure μ] in
private theorem integrate_keys (hm : Y ≤ mΩ) (hY : Y = MeasurableSpace.comap key ⊤)
    {g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ i, (∫ x in {x | key x = i}, g x ∂μ) = ∫ x in {x | key x = i}, f x ∂μ)
    (s : Set Ω) (hs : MeasurableSet[Y] s) :
    (∫ x in s, g x ∂μ) = ∫ x in s, f x ∂μ := by
  classical
  rw [hY] at hs
  obtain ⟨U,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let t := univ.filter fun i => i ∈ U
  let cell (i : I) : Set Ω := {x | key x = i}
  have hi (i : I) (_ : i ∈ t) : MeasurableSet[mΩ] (cell i) := by
    apply hm
    rw [hY]
    exact ⟨{i},trivial,rfl⟩
  have hd : Set.PairwiseDisjoint (↑t) cell := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hx h => hij
      ((show key x = i from hx).symm.trans h)
  have hs : key ⁻¹' U = ⋃ i ∈ t, cell i := by
    ext x
    simp [cell,t]
  rw [hs, integral_biUnion_finset t hi hd (fun _ _ => hg.integrableOn),
    integral_biUnion_finset t hi hd (fun _ _ => hf.integrableOn)]
  exact sum_congr rfl fun i _ => he i

/-- Identify the conditional expectation from unconditioned integrals
on the fibers of one finite report. No positive lower bound for the
probability of a report value is needed. -/
theorem conditional (hm : Y ≤ mΩ) (hY : Y = MeasurableSpace.comap key ⊤)
    (ha : 0 < a) (hf : Integrable f μ)
    (he : ∀ i, (∫ x in {x | key x = i}, f x ∂μ) = a * μ.real {x | key x = i} * v i) :
    v ∘ key =ᵐ[μ] μ[a⁻¹ • f | Y] := by
  have hv : Measurable[Y] (v ∘ key) := by
    intro s _
    rw [hY]
    exact ⟨v ⁻¹' s,trivial,rfl⟩
  have hi : Integrable (v ∘ key) μ := by
    have hu : MemLp (v ∘ key) 2 μ := MemLp.of_bound
      (hv.mono hm le_rfl).aestronglyMeasurable (∑ i, ‖v i‖)
      (ae_of_all _ fun x => single_le_sum (f := fun i => ‖v i‖)
        (fun _ _ => norm_nonneg _) (mem_univ (key x)))
    exact hu.integrable (by norm_num)
  have hg : Integrable (a⁻¹ • f) μ := hf.const_mul (a⁻¹)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hg (fun _ _ _ => hi.integrableOn)
    (fun s hs _ => integrate_keys hm hY hg hi ?_ s hs) hv.stronglyMeasurable.aestronglyMeasurable
  intro i
  have hcell : MeasurableSet[mΩ] {x | key x = i} := by
    apply hm
    rw [hY]
    exact ⟨{i},trivial,rfl⟩
  have hv' : Set.EqOn (v ∘ key) (fun _ => v i) {x | key x = i} :=
    fun _ hx => congrArg v hx
  rw [setIntegral_congr_fun hcell hv', setIntegral_const, smul_eq_mul,
    show (∫ x in {x | key x = i}, (a⁻¹ • f) x ∂μ) =
      a⁻¹ * (∫ x in {x | key x = i}, f x ∂μ) from integral_const_mul _ _, he,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
