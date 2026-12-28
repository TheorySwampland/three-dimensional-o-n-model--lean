module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# Positive-field covariance for arbitrary bounded Borel readings

The interface estimate is independent of the field strength and the
radius. Conjugation invariance is required on the inner reading only.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Construction.WallGate StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

variable {R : ℕ} {w : Site → ℝ} {K k ε C D : ℝ} {F G : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

def read (R : ℕ) (w : Site → ℝ) (F : Observable) : ℝ :=
  tilted (Report.freeLaw (volume R)) (potential R w) F

def Mixes (R : ℕ) (w : Site → ℝ) (ε : ℝ) : Prop :=
  ∀ (F G : Observable) (C D : ℝ),
    Measurable F → DependsOn F (inner R : Set Site) → IsEven F → (∀ σ, |F σ| ≤ C) →
    Measurable G → DependsOn G (outer R : Set Site) → (∀ σ, |G σ| ≤ D) →
    |read R w (F * G) - read R w F * read R w G| ≤ C * D * ε

theorem continuous_estimate (o : ↥(volume R)) (hR : 0 < R) (hw : Profile ν K R w)
    (he : 0 ≤ ε)
    (hp : Aligned (source o w) (region (volume R) (inner R)) (region (volume R) (seam R)) (1+ε))
    (hq : Aligned (outside o) (region (volume R) (outer R)) (region (volume R) (seam R)) k)
    (hF : Continuous F) (hf : DependsOn F (inner R : Set Site)) (hi : IsEven F) (hC : ∀ σ, |F σ| ≤ C)
    (hG : Continuous G) (hg : DependsOn G (outer R : Set Site)) (hD : ∀ σ, |G σ| ≤ D) :
    |read R w (F * G) - read R w F * read R w G| ≤ C * D * (4*k*ε) := by
  have ho := (outer_subset R).trans (show right R ⊆ volume R from Finset.sdiff_subset)
  have h₁ := hf.mono (Finset.coe_subset.mpr (inner_subset R))
  have h₂ := hg.mono (Finset.coe_subset.mpr ho)
  have h₃ : DependsOn (F * G) (volume R : Set Site) :=
    fun _ _ e => congrArg₂ (· * ·) (h₁ e) (h₂ e)
  have h := (source_ferro o hw.1).covariance_le (outside_ferro o)
    (source_support o hw.2.1) (outside_support hR o) (separated R)
    (region_mono (show inner R ⊆ left R from Finset.inter_subset_right)) (region_mono (outer_subset R))
    (region_disjoint (inner_disjoint hR)) (region_disjoint (outer_disjoint R)) he hp hq
    (continuous_sample hF) (sample_depends (inner_subset R) hf) (sample_even hi h₁)
    (fun _ => hC _) (continuous_sample hG) (sample_depends ho hg) (fun _ => hD _)
  unfold read
  rw [tilted_eq_average o hw.2.1 (hX := hF.mul hG) h₃, tilted_eq_average o hw.2.1 hF h₁,
    tilted_eq_average o hw.2.1 hG h₂]
  exact h.trans_eq (by ring)

theorem tendsto_read (R : ℕ) (w : Site → ℝ) {g : ℕ → Observable}
    (hg : ∀ n, Continuous (g n)) (hb : ∀ n σ, |g n σ| ≤ C)
    (hl : ∀ᵐ σ ∂(Report.freeLaw (volume R)).toMeasure, Tendsto (fun n => g n σ) atTop (𝓝 (F σ))) :
    Tendsto (fun n => read R w (g n)) atTop (𝓝 (read R w F)) := by
  have ht := continuous_potential R w
  refine Tendsto.div_const (tendsto_integral_of_dominated_convergence (fun σ => C * potential R w σ)
    (fun n => ((hg n).mul ht).aestronglyMeasurable)
    (((potential_bounded R w).integrable _).const_mul _) ?_ ?_) _
  · refine fun n => .of_forall fun σ => ?_
    have hp : 0 < potential R w σ := Real.exp_pos _
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (hb n σ) hp.le
  · exact hl.mono fun _ h => h.mul_const _

theorem bounded_estimate (o : ↥(volume R)) (hR : 0 < R) (hw : Profile ν K R w)
    (he : 0 ≤ ε)
    (hp : Aligned (source o w) (region (volume R) (inner R)) (region (volume R) (seam R)) (1+ε))
    (hq : Aligned (outside o) (region (volume R) (outer R)) (region (volume R) (seam R)) k) :
    Mixes R w (4*k*ε) := by
  intro F G C D hF hf hi hC hG hg hD
  let μ := Report.freeLaw (volume R)
  obtain ⟨f,hf',hs,hc,he',hl⟩ := approximate_even μ hF hf hC hi
  obtain ⟨g,hg',ht,hd,hm,_⟩ := approximate μ μ hG hg hD
  have hfg : Tendsto (fun n => read R w (f n * g n)) atTop (𝓝 (read R w (F * G))) := by
    refine tendsto_read R w (C := C*D) (fun n => (hf' n).mul (hg' n)) (fun n σ => ?_) ?_
    · rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hc _ _) (hd _ _) (abs_nonneg _) ((abs_nonneg _).trans (hc n σ))
    · filter_upwards [hl,hm] with σ h₁ h₂
      exact h₁.mul h₂
  refine le_of_tendsto' ((hfg.sub ((tendsto_read R w hf' hc hl).mul
    (tendsto_read R w hg' hd hm))).abs) (fun n => ?_)
  exact continuous_estimate o hR hw he hp hq (hf' n) (hs n) (he' n) (hc n)
    (hg' n) (ht n) (hd n)

theorem Small.mixes (h : Small ν) (ht : Current.BoundedTwist) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in atTop, ∃ w : Site → ℝ, Profile ν K R w ∧ Mixes R w ε := by
  obtain ⟨k,hk,hq⟩ := outside_aligned ht
  obtain ⟨K,hK,hp⟩ := h (ε / (4*k)) (by positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [hp, eventually_gt_atTop 0] with R hp hr
  obtain ⟨w,hw,hp⟩ := hp
  obtain ⟨x,hx⟩ := Angle.wall_nonempty (by omega : 1 ≤ 128*R)
  have hv : x ∈ volume R := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hx).1, Angle.wall_disjoint_of_lt (by omega : R/8 < 128*R) x hx⟩
  let o : ↥(volume R) := ⟨x,hv⟩
  have hu := bounded_estimate o hr hw (by positivity : 0 ≤ ε / (4*k)) (hp o) (hq R hr o)
  rw [mul_div_cancel₀ _ (by positivity : (4:ℝ)*k ≠ 0)] at hu
  exact ⟨w,hw,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
