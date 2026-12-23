module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Limit
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Sums over tuples of lattice sites are integrals of functions of the cells. A uniform limit on an exhaustion together with one integrable envelope passes to the integral along an arbitrary filter, including ultrafilters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation
open Harmonic.Spatial (point index unit)
open scoped Topology ENNReal
variable {κ : Type} [Fintype κ] {v : ℕ} {α : Type*} {f : Filter α}

theorem measurable_index (v : ℕ) : Measurable (index v) :=
  OrderedPhase.Rotation.measurable_index (Harmonic.Volume.scale v)

theorem cell_volume (v : ℕ) (x : Site) :
    volume.real (index v ⁻¹' {x}) = (((2:ℝ)^v)^3)⁻¹ := by
  classical
  have h := OrderedPhase.Rotation.integral_index (Harmonic.Volume.scale v)
    (fun y => if y = x then 1 else 0) {x} fun y hy => by simpa using hy
  rw [tsum_ite_eq] at h
  have hs : (fun X => if OrderedPhase.Rotation.index (Harmonic.Volume.scale v) X = x then (1:ℝ) else 0) =
      (index v ⁻¹' {x}).indicator 1 := by
    funext X
    simp only [indicator,mem_preimage,mem_singleton_iff,Pi.one_apply]
    rfl
  rw [hs,integral_indicator_one ((measurableSet_singleton x).preimage (measurable_index v)),mul_one] at h
  rw [h,Harmonic.Volume.scale,inv_pow]

theorem cell_finite (v : ℕ) (x : Site) : volume (index v ⁻¹' {x}) ≠ ∞ := by
  intro h
  have := cell_volume v x
  rw [Measure.real,h,ENNReal.toReal_top] at this
  exact (inv_pos.mpr (by positivity : (0:ℝ) < ((2:ℝ)^v)^3)).ne this

def cells (v : ℕ) (X : κ → Point 2) : κ → Site := fun k => index v (X k)

omit [Fintype κ] in
theorem measurable_cells (v : ℕ) : Measurable (cells (κ := κ) v) :=
  Measurable.of_eval fun k => (measurable_index v).comp (measurable_pi_apply k)

/-- A finitely supported lattice sum is the integral over the cells. -/
theorem grid_integral (v : ℕ) (F : (κ → Site) → ℝ) (S : Finset (κ → Site)) (h : ∀ x ∉ S, F x = 0) :
    Integrable (fun X : κ → Point 2 => F (cells v X)) ∧
    (∫ X : κ → Point 2, F (cells v X)) = (((2:ℝ)^v)^3)⁻¹^Fintype.card κ * ∑ x ∈ S, F x := by
  classical
  let C (x : κ → Site) : Set (κ → Point 2) := univ.pi fun k => index v ⁻¹' {x k}
  have hm (x : κ → Site) : MeasurableSet (C x) := MeasurableSet.univ_pi fun k =>
    (measurableSet_singleton _).preimage (measurable_index v)
  have hv (x : κ → Site) : volume.real (C x) = (((2:ℝ)^v)^3)⁻¹^Fintype.card κ := by
    rw [Measure.real,volume_pi_pi,ENNReal.toReal_prod]
    rw [show (∏ k, (volume (index v ⁻¹' {x k})).toReal) = ∏ _k : κ, (((2:ℝ)^v)^3)⁻¹ from
      Finset.prod_congr rfl fun k _ => cell_volume v (x k),Finset.prod_const,Finset.card_univ]
  have hf (x : κ → Site) : volume (C x) ≠ ∞ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_ne_top fun k _ => cell_finite v (x k)
  have hi (x : κ → Site) : Integrable ((C x).indicator fun _ => F x) :=
    (integrableOn_const (hf x)).integrable_indicator (hm x)
  have he : (fun X : κ → Point 2 => F (cells v X)) = fun X => ∑ x ∈ S, (C x).indicator (fun _ => F x) X := by
    funext X
    have hc (x : κ → Site) : (C x).indicator (fun _ => F x) X = if cells v X = x then F x else 0 := by
      rw [indicator]
      refine if_congr ?_ rfl rfl
      simp only [C,mem_univ_pi,mem_preimage,mem_singleton_iff,funext_iff,cells]
    simp only [hc,Finset.sum_ite_eq]
    split
    · rfl
    · exact h _ ‹_›
  rw [he]
  refine ⟨integrable_finsetSum _ fun x _ => hi x,?_⟩
  rw [integral_finsetSum _ fun x _ => hi x,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator (hm x),setIntegral_const,hv,smul_eq_mul]

/-- Uniform convergence on an exhaustion with one envelope suffices along any filter. -/
theorem exhaust {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : α → Ω → ℝ} {G B : Ω → ℝ} (W : ℕ → Set Ω) (hW : ∀ n, MeasurableSet (W n)) (hm : Monotone W)
    (hc : ∀ᵐ X ∂μ, ∃ n, X ∈ W n) (hB : Integrable B μ) (hF : ∀ᶠ a in f, AEStronglyMeasurable (F a) μ)
    (hG : AEStronglyMeasurable G μ) (hb : ∀ᶠ a in f, ∀ᵐ X ∂μ, |F a X| ≤ B X)
    (hg : ∀ᵐ X ∂μ, |G X| ≤ B X) (hu : ∀ n, TendstoUniformlyOn F G f (W n)) :
    Tendsto (fun a => ∫ X, F a X ∂μ) f (𝓝 (∫ X, G X ∂μ)) := by
  have hz : Tendsto (fun n => ∫ X in (W n)ᶜ, B X ∂μ) atTop (𝓝 0) := by
    have hi : (⋂ n, (W n)ᶜ) =ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [hc] with X hX
      simp only [mem_iInter,mem_compl_iff,mem_empty_iff_false,iff_false,not_forall,not_not]
      exact hX
    have h := tendsto_setIntegral_of_antitone (μ := μ) (f := B) (fun n => (hW n).compl)
      (fun _ _ h => compl_subset_compl.mpr (hm h)) ⟨0,hB.integrableOn⟩
    rwa [setIntegral_congr_set hi,setIntegral_empty] at h
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds (by positivity : 0 < ε/8))).exists
  let c := ε/(4*(μ.real univ+1))
  have hμ : 0 ≤ μ.real univ := measureReal_nonneg
  have hp : 0 < c := by positivity
  filter_upwards [hF,hb,Metric.tendstoUniformlyOn_iff.mp (hu n) c hp] with a hFa hba hua
  have hFi : Integrable (F a) μ := hB.mono' hFa hba
  have hGi : Integrable G μ := hB.mono' hG hg
  rw [Real.dist_eq,← integral_sub hFi hGi]
  refine (abs_integral_le_integral_abs).trans_lt ?_
  have hd : Integrable (fun X => |F a X-G X|) μ := (hFi.sub hGi).abs
  rw [← integral_add_compl (hW n) hd]
  have h₁ : ∫ X in W n, |F a X-G X| ∂μ ≤ c * μ.real univ := by
    have hh := setIntegral_mono_on hd.integrableOn (integrableOn_const (C := c) (measure_ne_top μ (W n)))
      (hW n) fun X hX => by
        have := hua X hX
        rw [Real.dist_eq,abs_sub_comm] at this
        exact this.le
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hp.le)
  have h₂ : ∫ X in (W n)ᶜ, |F a X-G X| ∂μ ≤ 2 * ∫ X in (W n)ᶜ, B X ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae hd.integrableOn (hB.integrableOn.const_mul 2) ?_
    filter_upwards [hba,hg] with X h h'
    calc |F a X-G X| ≤ |F a X|+|G X| := abs_sub _ _
      _ ≤ 2*B X := by linarith only [h,h']
  have hk : c * μ.real univ ≤ ε/4 := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [he,hμ]
  linarith only [h₁,h₂,hn,hk,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
