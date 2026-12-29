module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Planar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Predict a bounded digit reading by another finite digit reading on the chosen plane window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open MeasureTheory Filter StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator
open Scaling.Equator.Prior (flat)
open Scaling.Selection.Network.Eliminate.Origin.Outside
open Recovery.Cell (information information_le information_eq measurable_local)
open Recovery.Relay.Label (integral_mul_condExp)
open Stress.Fixed.Gap.Report (Test)

local notation "Ω" => SpinConfiguration 2

private theorem read_measurable (T : Finset Plane.Bit) {E : Type*} [MeasurableSpace E]
    (f : UniqueCFT.Entropy.Pattern T → E) :
    Measurable (fun σ : Ω => f (readPattern T (Plane.word σ))) :=
  (measurable_of_countable f).comp
    ((Measurable.of_eval fun _ => measurable_pi_apply _).comp Plane.measurable_word)

private theorem read_local (A : Finset Sweep.Site) (k : ℕ)
    (f : UniqueCFT.Entropy.Pattern (Plane.block k A) → ℝ) :
    Measurable[information (flat A : Set Site)] (fun σ : Ω => f (readPattern _ (Plane.word σ))) := by
  refine measurable_local (read_measurable _ f) fun σ τ h => ?_
  apply congrArg f
  funext j
  have hj := (Plane.mem_block.mp j.property).1
  change Plane.digit j.val.2 (σ (Plane.place j.val.1)) =
    Plane.digit j.val.2 (τ (Plane.place j.val.1))
  rw [h _ (Finset.mem_image_of_mem _ hj)]

/-- On the true lattice law the residual has small pairing with every unit digit test
on the chosen sites, at any depth. -/
theorem restrict_value (ν : ProbabilityMeasure Ω) (b : Hole.Reading) (A : Finset Sweep.Site)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : Hole.Reading, (∀ j ∈ c.s, j.1 ∈ A) ∧
      ∀ k : ℕ, ∀ f : UniqueCFT.Entropy.Pattern (Plane.block k A) → ℝ, (∀ p, |f p| ≤ 1) →
        |∫ σ, f (readPattern (Plane.block k A) (Plane.word σ)) *
          (b.value σ-c.value σ) ∂ν.toMeasure| ≤ η := by
  let μ := ν.toMeasure
  let J := μ[b.value | information (flat A : Set Site)]
  let F : Ω → ℝ := fun σ => max (-1) (min 1 (J σ))
  have hL := information_le (flat A : Set Site)
  have hb : Test b.value 1 := ⟨read_measurable b.s b.f,fun _ => b.le_one _⟩
  have hF : Measurable[information (flat A : Set Site)] F :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hFdep : DependsOn F (flat A : Set Site) := by
    apply CenterPlane.dependsOn_of_observed
    rw [← information_eq]
    exact hF
  have hFt : Test F 1 :=
    ⟨hF.mono hL le_rfl,fun _ => abs_le.mpr ⟨le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hFJ : F =ᵐ[μ] J := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs
      (m := information (flat A : Set Site)) (μ := μ) (.of_forall hb.2)] with σ hσ
    obtain ⟨hl,hu⟩ := abs_le.mp (show |J σ| ≤ 1 from hσ)
    change max (-1) (min 1 (J σ)) = J σ
    rw [min_eq_right hu,max_eq_right hl]
  obtain ⟨l,hl⟩ := (Guard.approximate ν (flat A) hFt.1 hFdep zero_le_one hFt.2 hη).exists
  obtain ⟨g,hg,hclose⟩ := hl
  let c : Hole.Reading := ⟨Plane.block l A,g ∘ (Guard.planar l A).symm,fun _ => hg _⟩
  have hcval (σ : Ω) : c.value σ = g (readPattern (Guard.bits l (flat A)) (Guard.word σ)) := by
    change g ((Guard.planar l A).symm (readPattern (Plane.block l A) (Plane.word σ))) = _
    rw [← Guard.planar_read,Equiv.symm_apply_apply]
  have hc : Test c.value 1 := ⟨read_measurable c.s c.f,fun _ => c.le_one _⟩
  refine ⟨c,fun _ hj => (Plane.mem_block.mp hj).1,fun k f hf => ?_⟩
  let q σ := f (readPattern (Plane.block k A) (Plane.word σ))
  have hq : Test q 1 := ⟨read_measurable _ f,fun _ => hf _⟩
  have hqL : Measurable[information (flat A : Set Site)] q := read_local A k f
  have hJ : (∫ σ, b.value σ*q σ ∂μ) = ∫ σ, J σ*q σ ∂μ :=
    integral_mul_condExp hL (hb.integrable μ) hqL ((hb.mul hq).integrable μ)
  have he : (∫ σ, q σ*(b.value σ-c.value σ) ∂μ) =
      ∫ σ, q σ*(F σ-c.value σ) ∂μ := by
    simp_rw [mul_comm (q _), sub_mul]
    rw [integral_sub ((hb.mul hq).integrable μ) ((hc.mul hq).integrable μ),
      integral_sub ((hFt.mul hq).integrable μ) ((hc.mul hq).integrable μ),hJ]
    exact congrArg (· - ∫ σ, c.value σ*q σ ∂μ)
      (integral_congr_ae (hFJ.symm.mul (EventuallyEq.rfl : q =ᵐ[μ] q)))
  change |∫ σ, q σ*(b.value σ-c.value σ) ∂μ| ≤ η
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := (hFt.integrable μ).sub (hc.integrable μ)
  have hqi := ((hq.mul hFt).integrable μ).sub ((hq.mul hc).integrable μ)
  have hi' : Integrable (fun σ => q σ*(F σ-c.value σ)) μ := by
    convert hqi using 1
    funext σ
    simp only [Pi.sub_apply,mul_sub]
  refine (integral_mono hi'.abs hi.abs fun σ => ?_).trans ?_
  · change |q σ*(F σ-c.value σ)| ≤ |F σ-c.value σ|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hq.2 σ)
  · simpa only [Pi.sub_apply,hcval] using hclose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
