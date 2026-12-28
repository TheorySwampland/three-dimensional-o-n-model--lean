module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Monotone

/-! Uniform exponential-square control and vanishing mean absolute
error for moving linear measurements on a convergent field sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

variable {μ : FieldLaw 2} {X : ℕ → FieldLaw 2} {p f : RealTest} {g : ℕ → RealTest}

theorem cap_of_compact (hf : HasCompactSupport ⇑f) :
    ∃ q : RealTest, Collision.Window q ∧ ∀ y, |f y| ≤ q y := by
  obtain ⟨R,hR,hr⟩ := hf.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨C,hC⟩ := hf.isCompact.exists_bound_of_continuousOn f.continuous.continuousOn
  let b : ContDiffBump (0 : Point 2) := ⟨R,R+1,hR,lt_add_one _⟩
  let q : RealTest := |C| • b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨q,⟨b.hasCompactSupport.smul_left (f := fun _ => |C|),
    fun _ => mul_nonneg (abs_nonneg _) b.nonneg⟩,fun y => ?_⟩
  change |f y| ≤ |C| * b y
  by_cases hy : y ∈ tsupport ⇑f
  · rw [b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hr y hy),mul_one,← Real.norm_eq_abs]
    exact (hC _ hy).trans (le_abs_self _)
  rw [image_eq_zero_of_notMem_tsupport hy,abs_zero]
  exact mul_nonneg (abs_nonneg _) b.nonneg

def Capped (μ : FieldLaw 2) (B : ℝ) (p : RealTest) : Prop :=
  ∀ f : RealTest, HasCompactSupport ⇑f → (∀ y, |f y| ≤ p y) → ∀ i : Fin 2,
    Controlled μ (Signal.rate B) (max 2 B) (fun ω => ω (componentTest i f))

private theorem capped_of_le (hm : RegularLaw μ) (hp : Collision.Window p)
    {B : ℝ} (hv : |variance μ p| ≤ B) : Capped μ B p := by
  intro f hf he i
  exact (controlled_of_envelope hm hf hp he i).weaken (Signal.rate_pos _).le
    (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hv.trans (le_abs_self _))) zero_le_two))
    (max_le_max le_rfl ((le_abs_self _).trans hv))

theorem capped (hm : ∀ n, RegularLaw (X n)) (hl : HasFieldLimit atTop X μ)
    (hp : Collision.Window p) :
    ∃ B : ℝ, Capped μ B p ∧ ∀ᶠ n in atTop, Capped (X n) B p := by
  have ht : Tendsto (fun n => |variance (X n) p|) atTop (𝓝 |variance μ p|) :=
    (((Complex.continuous_re.tendsto _).comp
      (tendsto_moment hl [p+p] [p+p])).const_mul 4).abs
  have he := lt_add_one |variance μ p|
  exact ⟨_,capped_of_le (RegularLaw.of_limit hm hl) hp he.le,
    (ht.eventually_le_const he).mono fun n hn => capped_of_le (hm n) hp hn⟩

theorem Motion.controlled (hg : Motion g f) (hm : ∀ n, RegularLaw (X n))
    (hl : HasFieldLimit atTop X μ) :
    ∃ B : ℝ, ∀ i : Fin 2,
      Controlled μ (Signal.rate B) (max 2 B) (fun ω => ω (componentTest i f)) ∧
      ∀ᶠ n in atTop, Controlled (X n) (Signal.rate B) (max 2 B)
        (fun ω => ω (componentTest i (g n))) := by
  obtain ⟨p,hp,hg'⟩ := hg.uniform
  obtain ⟨q,hq,hh⟩ := cap_of_compact hg.compact
  have hr : Collision.Window (p+q) :=
    ⟨hp.1.add hq.1,fun y => add_nonneg (hp.2 y) (hq.2 y)⟩
  obtain ⟨B,hμ,hX⟩ := capped hm hl hr
  refine ⟨B,fun i => ⟨hμ f hg.compact (fun y => le_add_of_nonneg_of_le (hp.2 y) (hh y)) i,?_⟩⟩
  filter_upwards [hX,hg' 1 one_pos] with n hn he
  refine hn _ (hg.support n) (fun y => ?_) i
  rw [← sub_add_cancel (g n y) (f y)]
  exact (abs_add_le _ _).trans
    (add_le_add ((he y).trans_eq (one_mul _)) (hh y))

theorem Motion.error (hg : Motion g f) (hm : ∀ n, RegularLaw (X n))
    (hl : HasFieldLimit atTop X μ) (i : Fin 2) :
    Tendsto (fun n => ∫ ω, |ω (componentTest i (g n)) - ω (componentTest i f)|
      ∂(X n).toMeasure) atTop (𝓝 0) := by
  obtain ⟨p,hp,hg'⟩ := hg.uniform
  obtain ⟨B,_,hX⟩ := capped hm hl hp
  let A := momentCost (Signal.rate B) (max 2 B) 1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := ε / (|A| + 1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [hg' d hd,hX] with n hn hx
  let q : RealTest := d⁻¹ • (g n - f)
  have hq : HasCompactSupport ⇑q :=
    ((hg.support n).sub hg.compact).smul_left (f := fun _ => d⁻¹)
  have hu (y) : |q y| ≤ p y := by
    change |d⁻¹ * (g n y - f y)| ≤ _
    rw [abs_mul,abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd]
    exact hn y
  have hb := ((hx q hq hu i).abs_moment (Signal.rate_pos _)
    (one_le_two.trans (le_max_left ..)) 1).2
  have he (ω : Field 2) : |ω (componentTest i q)| ^ 1 =
      d⁻¹ * |ω (componentTest i (g n)) - ω (componentTest i f)| := by
    simp only [q,componentTest,map_smul,map_sub,smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr hd),pow_one]
  simp_rw [he,integral_const_mul] at hb
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine ((inv_mul_le_iff₀ hd).mp hb).trans_lt ?_
  have h := mul_lt_mul_of_pos_left ((le_abs_self A).trans_lt (lt_add_one _)) hd
  rwa [show d * (|A|+1) = ε from div_mul_cancel₀ _ (by positivity)] at h

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
