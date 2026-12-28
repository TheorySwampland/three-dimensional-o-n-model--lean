module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Converge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular

/-!
# From lattice tests of a region to its magnetic space

An exponential of the field is close to a bounded function of finitely
many readings against all lattice functions of a region. The same bound
then holds in the limit against the whole magnetic space of the region.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Window (raw)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within regionSpace)
open Current.Lattice.Identify (sampled sampled_above)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}
    {U : Set (Point 2)} {Φ : Field 2 → ℝ} {P F G : Space μ}

theorem tame_prod (hS : IsRawField S) {ι : Type} (s : Finset ι) {Φ : ι → Field 2 → ℝ}
    (h : ∀ i ∈ s, Tame ν S z a (Φ i)) : Tame ν S z a fun ω => ∏ i ∈ s, Φ i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tame_const (ν := ν) (z := z) (a := a) hS 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul hS
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Every algebraic function of the region is read by local lattice functions. -/
theorem span_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (hm : HasProducts μ)
    (hP : P ∈ Submodule.span ℝ {P | ∃ b : Block, Within U b ∧ P = raw hm b}) :
    ∃ Φ : Field 2 → ℝ, Tame ν S z a Φ ∧ (⇑P =ᵐ[μ.toMeasure] Φ) ∧
      ∀ b : Spacing, DependsOn (fun σ => Φ (sampled z S b σ)) {x | location b x ∈ U} := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨b, hb, rfl⟩ := hP
    refine ⟨b.value, tame_prod hS Finset.univ fun i _ =>
      tame_field hν hS h ha (Block.tests_compact (fun i => (hb i).1) i),
      Stress.Shear.Net.Law.product_ae hm b.tests, fun t σ τ hστ => ?_⟩
    exact Finset.prod_congr rfl fun i _ => sampled_above hS z t (b.l i) (hb i).1
      fun x hx => hστ x ((hb i).2 hx)
  | zero => exact ⟨fun _ => 0, tame_const hS 0, Lp.coeFn_zero _ _ _, fun _ _ _ _ => rfl⟩
  | add P Q _ _ hP hQ =>
    obtain ⟨Φ, h₁, h₂, h₃⟩ := hP
    obtain ⟨Ψ, h₁', h₂', h₃'⟩ := hQ
    refine ⟨fun ω => Φ ω + Ψ ω, h₁.add hS h₁', ?_, fun b σ τ hστ =>
      congrArg₂ (· + ·) (h₃ b hστ) (h₃' b hστ)⟩
    filter_upwards [Lp.coeFn_add P Q, h₂, h₂'] with ω e₁ e₂ e₃
    rw [e₁, Pi.add_apply, e₂, e₃]
  | smul c P _ hP =>
    obtain ⟨Φ, h₁, h₂, h₃⟩ := hP
    refine ⟨fun ω => c * Φ ω, (tame_const hS c).mul hS h₁, ?_, fun b σ τ hστ =>
      congrArg (c * ·) (h₃ b hστ)⟩
    filter_upwards [Lp.coeFn_smul c P, h₂] with ω e₁ e₂
    rw [e₁, Pi.smul_apply, e₂, smul_eq_mul]

theorem inner_reading {Ψ : Field 2 → ℝ} (hP : ⇑P =ᵐ[μ.toMeasure] Φ) (hF : ⇑F =ᵐ[μ.toMeasure] Ψ) :
    ⟪P, F⟫ = ∫ ω, Φ ω * Ψ ω ∂μ.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hP, hF] with ω h₁ h₂
  rw [h₁, h₂, Real.inner_apply]

/-- The bound against local lattice functions passes to the magnetic space. -/
theorem limit_near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (hm : HasProducts μ)
    {f : SpinTest 2} (hf : HasCompactSupport ⇑f) {n : ℕ} {g : Fin n → SpinTest 2}
    {H : (Fin n → ℝ) → ℝ} (hH : Continuous H) {B : ℝ} (hB : ∀ x, |H x| ≤ B)
    (hF : ⇑F =ᵐ[μ.toMeasure] fun ω => Real.exp (ω f))
    (hG : ⇑G =ᵐ[μ.toMeasure] fun ω => H fun i => ω (g i)) {e : ℝ}
    (hl : ∃ᶠ k in atTop, ∀ Z : Observable, IsBoundedObservable Z →
      DependsOn Z {x | Stress.position (a k) x ∈ U} →
        |∫ σ, Z σ * (Real.exp (sampled z S (a k) σ f) - H fun i => sampled z S (a k) σ (g i))
          ∂ν.toMeasure| ≤ e * √(∫ σ, Z σ ^ 2 ∂ν.toMeasure)) :
    ∀ Z ∈ regionSpace hm U, |⟪Z, F - G⟫| ≤ e * ‖Z‖ := by
  let Ψ : Field 2 → ℝ := fun ω => Real.exp (ω f) + -1 * H fun i => ω (g i)
  have hΨ : Tame ν S z a Ψ := by
    refine (tame_exp hν hS h ha hf).add hS ((tame_const hS (-1)).mul hS (tame_bounded hS ?_ fun ω => hB _))
    exact hH.comp (continuous_pi fun i => continuous_eval_const (g i))
  have hFG : ⇑(F - G) =ᵐ[μ.toMeasure] Ψ := by
    filter_upwards [Lp.coeFn_sub F G, hF, hG] with ω e₁ e₂ e₃
    rw [e₁, Pi.sub_apply, e₂, e₃]
    simp only [Ψ]
    ring
  have hc : IsClosed {Z : Space μ | |⟪Z, F - G⟫| ≤ e * ‖Z‖} :=
    isClosed_le (continuous_id.inner continuous_const).abs (continuous_const.mul continuous_norm)
  refine fun Z hZ => closure_minimal (fun P hP => ?_) hc hZ
  obtain ⟨Φ, h₁, h₂, h₃⟩ := span_local hν hS h ha hm hP
  have t₁ := ((h₁.mul hS hΨ).limit hS h ha).2.abs
  have t₂ := (Real.continuous_sqrt.tendsto _).comp ((h₁.mul hS h₁).limit hS h ha).2
  have hle := le_of_tendsto_of_tendsto_of_frequently t₁ (t₂.const_mul e) (hl.mono fun k hk => by
    have hb : IsBoundedObservable fun σ => Φ (sampled z S (a k) σ) :=
      .of_continuous (h₁.continuous.comp (sampled_field hS z (a k)))
    have h₄ := hk _ hb (h₃ (a k))
    refine le_trans (le_of_eq (congrArg abs (integral_congr_ae (.of_forall fun σ => ?_))))
      (h₄.trans_eq (congrArg (e * √·) (integral_congr_ae (.of_forall fun σ => ?_))))
    · simp only [Ψ]
      ring
    · exact sq _)
  have hn : ‖P‖ = √(∫ ω, Φ ω * Φ ω ∂μ.toMeasure) := by
    rw [← inner_reading h₂ h₂, norm_eq_sqrt_real_inner]
  change |⟪P, F - G⟫| ≤ e * ‖P‖
  rw [inner_reading h₂ hFG, hn]
  exact hle

/-- The norm of the limiting function. -/
theorem limit_norm (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ha : Vanishing a) {n : ℕ} {g : Fin n → SpinTest 2} {H : (Fin n → ℝ) → ℝ} (hH : Continuous H)
    {B N : ℝ} (hB : ∀ x, |H x| ≤ B) (hN : 0 ≤ N)
    (hG : ⇑G =ᵐ[μ.toMeasure] fun ω => H fun i => ω (g i))
    (hl : ∃ᶠ k in atTop, (∫ σ, (H fun i => sampled z S (a k) σ (g i)) ^ 2 ∂ν.toMeasure) ≤ N ^ 2) :
    ‖G‖ ≤ N := by
  have hT : Tame ν S z a fun ω => H fun i => ω (g i) :=
    tame_bounded hS (hH.comp (continuous_pi fun i => continuous_eval_const (g i))) fun ω => hB _
  have ht := ((hT.mul hS hT).limit hS h ha).2
  have hle := le_of_tendsto_of_frequently ht (hl.mono fun k hk =>
    (integral_congr_ae (.of_forall fun σ => (sq _).symm)).trans_le hk)
  refine le_of_sq_le_sq ?_ hN
  rw [← real_inner_self_eq_norm_sq, inner_reading hG hG]
  exact hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
