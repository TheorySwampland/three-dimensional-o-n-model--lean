module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Damping
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Hankel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Power
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The positive axis spectrum for a genuine magnetic cluster law.
Coherence under delay gives the possibly infinite measure. The strict
large-distance bound then excludes a mass at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Set
open scoped Topology NNReal

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {σ τ : Measure ℝ} {r η : ℝ}

structure AxialMeasure (σ : Measure ℝ) (μ : FieldLaw 2) : Prop where
  energy : ∀ᵐ x ∂σ, 0 ≤ x
  damp : ∀ r : ℝ, 0 < r → Integrable (fun x => Real.exp (-(r * x))) σ
  reads : Reads σ μ

theorem AxialMeasure.unique (h : AxialMeasure σ μ) (k : AxialMeasure τ μ) : σ = τ :=
  laplace_ext h.energy k.energy (h.damp 1 one_pos) (k.damp 1 one_pos)
    fun t ht => (h.reads t ht).trans (k.reads t ht).symm

private structure Delay (μ : FieldLaw 2) (r : ℝ) (σ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure σ
  energy : ∀ᵐ x ∂σ, 0 ≤ x
  reads : ∀ s : ℝ, 0 ≤ s → laplace σ s = line μ (r + s)

private theorem delay_exists (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hr : 0 < r) :
    ∃ σ, Delay μ r σ := by
  obtain ⟨ρ, hρ⟩ := delayed hν hS hp hμ hr
  have hm : Measurable (fun x : ℝ≥0 => (x : ℝ)) := by fun_prop
  refine ⟨ρ.toMeasure.map (fun x : ℝ≥0 => (x : ℝ)), inferInstance, ?_, ?_⟩
  · exact (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun x => x.property)
  · intro s hs
    rw [laplace, integral_map (f := fun x => Real.exp (-(s * x))) hm.aemeasurable (by fun_prop)]
    simpa only [neg_mul] using hρ s hs

private theorem Delay.later (h : Delay μ r σ) {t : ℝ} (ht : 0 ≤ t) :
    Delay μ (r + t) (damping σ t) := by
  have := h.finite
  refine ⟨damping_finite.mpr ?_, damping_ae.mpr h.energy, ?_⟩
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [h.energy] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx))
  · intro s hs
    rw [laplace_damping, h.reads _ (add_nonneg ht hs), add_assoc]

private theorem Delay.unique (h : Delay μ r σ) (k : Delay μ r τ) : σ = τ := by
  have := h.finite
  have := k.finite
  exact finite_laplace_ext h.energy k.energy fun n =>
    (h.reads _ (Nat.cast_nonneg n)).trans (k.reads _ (Nat.cast_nonneg n)).symm

theorem axialMeasure_exists (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) : ∃! σ, AxialMeasure σ μ := by
  obtain ⟨τ, hτ⟩ := delay_exists hν hS hp hμ one_pos
  let σ := damping τ (-1)
  have hh (r : ℝ) (hr : 0 < r) : Delay μ r (damping σ r) := by
    obtain ⟨ρ, hρ⟩ := delay_exists hν hS hp hμ hr
    have he : damping σ r = ρ := by
      apply damping_injective 1
      change damping (damping (damping τ (-1)) r) 1 = damping ρ 1
      rw [damping_add, damping_add, show -1 + (r + 1) = r by ring]
      have hu := hτ.later hr.le
      rw [add_comm] at hu
      exact hu.unique (hρ.later one_pos.le)
    rwa [he]
  have hv : AxialMeasure σ μ := by
    refine ⟨damping_ae.mpr hτ.energy, fun r hr => damping_finite.mp (hh r hr).finite, ?_⟩
    intro r hr
    simpa only [laplace_damping, add_zero] using (hh r hr).reads 0 le_rfl
  exact ⟨σ, hv, fun _ h => h.unique hv⟩

theorem AxialMeasure.strict (h : AxialMeasure σ μ) (hg : Thermal.Reheat.Strict (line μ) η) :
    NeZero σ ∧ ∀ᵐ x ∂σ, 0 < x := by
  have h1 : 0 < laplace σ 1 := (h.reads 1 one_pos).symm ▸ hg.positive 1 one_pos
  refine ⟨⟨fun he => ?_⟩, ?_⟩
  · simp [he, laplace] at h1
  let f := (Iic (0 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ))
  have hf : 0 ≤ f := indicator_nonneg (fun _ _ => one_pos.le)
  have hb (r) (hr : 0 < r) (x : ℝ) : f x ≤ Real.exp (-(r * x)) := by
    by_cases hx : x ∈ Iic (0 : ℝ)
    · rw [show f x = 1 from indicator_of_mem hx _]
      exact Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hx))
    rw [show f x = 0 from indicator_of_notMem hx _]
    exact (Real.exp_pos _).le
  have hi : Integrable f σ := by
    refine (h.damp 1 one_pos).mono' (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hf x)]
    exact hb _ one_pos _
  have hz : ∫ x, f x ∂σ = 0 := by
    apply le_antisymm _ (integral_nonneg hf)
    by_contra! hp
    obtain ⟨c, _, hc, _, HH⟩ := hg.growth
    have ht := ((tendsto_rpow_atTop (add_pos one_pos hg.gap)).const_mul_atTop hc).atTop_mul_const hp
    obtain ⟨r, hr, he⟩ := ((eventually_ge_atTop 1).and (ht.eventually_gt_atTop (line μ 1))).exists
    have hr' := one_pos.trans_le hr
    have hu : (∫ x, f x ∂σ) ≤ line μ r :=
      (integral_mono hi (h.damp _ hr') (hb r hr')).trans_eq (h.reads _ hr')
    have hv := (HH 1 r one_pos hr).1
    rw [div_one] at hv
    exact he.not_ge ((mul_le_mul_of_nonneg_left hu (by positivity)).trans hv)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hf hi).mp hz] with x hx
  by_contra! hn
  simp only [f, indicator_of_mem (mem_Iic.mpr hn), Pi.zero_apply, one_ne_zero] at hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
