module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Joint

/-!
# The joint Palm bound for an actual two-net insertion

The first and sixth moments are taken after summing absolute values
over every displacement. The total uses three powers of the cutoff for
the number of visible roots and twenty-four for an individual root.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {M : ℝ} {r : ℕ}

private theorem integral_le_sixth {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf : MemLp f 6 Q) :
    (∫ x, f x ∂Q) ≤ lpNorm f 6 Q := by
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, ← toReal_eLpNorm,
    ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem joint_mass_two (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    {μ : Grid.Law} (hμ : Grid.Input ν r μ) :
    let Q := (N.palmLaw b).toMeasure.prod μ.toMeasure
    MemLp (mass r (N.changes W ν p b)) 2 Q ∧
      lpNorm (mass r (N.changes W ν p b)) 2 Q ≤ jointPrice N.k W * M ^ 27 := by
  obtain ⟨h,h'⟩ := N.joint_mass W hν hc p b hr hM hμ
  refine ⟨h.mono_exponent (by norm_num),le_trans ?_ h'⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private theorem section_integrable {X : Sample → Observable} {π : Measure Sample}
    [IsProbabilityMeasure π]
    (hm : Measurable (fun z : Sample × SpinConfiguration 2 => X z.1 z.2))
    {C : ℝ} (hC : ∀ ω σ, |X ω σ| ≤ C) (σ : SpinConfiguration 2) :
    Integrable (fun ω => X ω σ) π := by
  have hv : Measurable (fun ω : Sample => (ω,σ)) := measurable_id.prodMk measurable_const
  have h : Measurable (fun ω => X ω σ) := hm.comp hv
  refine Integrable.of_bound h.aestronglyMeasurable C (.of_forall fun ω => ?_)
  exact (Real.norm_eq_abs _).trans_le (hC ω σ)

theorem planBound (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (he : Function.Even W.value) :
    PlanBound (N.palmLaw b).toMeasure ν r (N.changes W ν p b) (jointPrice N.k W * M ^ 27) := by
  have h₀ := (N.joint_mass W hν hc p b hr hM (Or.inl rfl)).1
  have h₁ := N.joint_mass W hν hc p b hr hM (μ := freeCube r) (Or.inr ⟨r,le_rfl,rfl⟩)
  have h₂ := N.joint_mass W hν hc p b hr hM (μ := freeCube (2*r))
    (Or.inr ⟨2*r,by omega,rfl⟩)
  refine ⟨lpNorm_nonneg.trans h₁.2, fun u _ => N.measurable_changes W ν p b u, ?_, ?_,
    fun u _ ω => (N.changes_uniform W hν hc p b hr hM ω u).support,
    fun u _ => .of_forall fun ω => (N.changes_uniform W hν hc p b hr hM ω u).mean,
    ⟨flip,N.preserving_palm_flip b, fun u _ => N.changes_reflect b W ν p hν he u⟩,
    h₁.1.integrable (by norm_num), (integral_le_sixth h₁.1).trans h₁.2, h₂.1, h₂.2⟩
  · intro u hu σ
    obtain ⟨C,hC⟩ := N.changes_bound W hν hc p b hr hM u hu
    exact section_integrable (X := fun ω => N.changes W ν p b ω u)
      (N.measurable_changes W ν p b u) hC σ
  · intro u hu
    refine (h₀.mono_exponent (by norm_num : (2 : ENNReal) ≤ 6)).mono'
      (N.measurable_changes W ν p b u).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun v => |N.changes W ν p b x.1 v x.2|)
      (fun _ _ => abs_nonneg _) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
