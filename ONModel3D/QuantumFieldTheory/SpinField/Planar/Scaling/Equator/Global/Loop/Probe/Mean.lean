module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Test

/-! The physical radius label and the time test are integrated on
one product space. The scale comparison only needs almost sure
support for the label law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Potential (cutoff cutoff_range cutoff_smooth)

def product (ρ : ProbabilityMeasure ℝ) (T : ℝ) :=
  (volume.restrict (Ioc 0 T)).prod ρ.toMeasure

instance (ρ : ProbabilityMeasure ℝ) (T : ℝ) : IsFiniteMeasure (product ρ T) := by
  unfold product
  infer_instance

def mean (ρ : ProbabilityMeasure ℝ) (T : ℝ) (n : ℕ) (f : ℝ × ℝ → ℝ) :=
  ∫ z, cutoff T n z.1 * f z ∂product ρ T

def scale (s : ℝ) (z : ℝ × ℝ) := exp (s + z.1)
def inner (s : ℝ) (z : ℝ × ℝ) := z.2 * scale s z

def test (ρ : ProbabilityMeasure ℝ) (T : ℝ) (n : ℕ) (s : ℝ) (F : ℝ → ℝ → ℝ) :=
  mean ρ T n (fun z => F (inner s z) (scale s z))

variable {ρ : ProbabilityMeasure ℝ} {T s : ℝ} {I : Set ℝ}
    {f g : ℝ × ℝ → ℝ} {n : ℕ}

theorem supports (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ I) (T : ℝ) :
    ∀ᵐ z ∂product ρ T, z ∈ Icc 0 T ×ˢ I := by
  have ht : ∀ᵐ z ∂product ρ T, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hk : ∀ᵐ z ∂product ρ T, z.2 ∈ I := Measure.quasiMeasurePreserving_snd.ae hρ
  exact (ht.and hk).mono fun _ hx => ⟨Ioc_subset_Icc_self hx.1,hx.2⟩

theorem gap (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (T s : ℝ) :
    ∀ᵐ z ∂product ρ T, Gap (inner s z + scale s z) (scale s z) := by
  filter_upwards [supports hρ T] with z hz
  have ht : 0 < scale s z := exp_pos _
  exact ⟨ht,by unfold inner; linarith only [mul_lt_mul_of_pos_right hz.2.1 ht]⟩

theorem observed_scale (ρ : ProbabilityMeasure ℝ) (T s : ℝ) :
    Observed (product ρ T) (scale s) := by
  refine ⟨measurable_exp.comp (measurable_const.add measurable_fst),exp (s+T),?_⟩
  filter_upwards [supports (I := univ) (ρ := ρ) (.of_forall fun _ => mem_univ _) T] with z hz
  rw [scale,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (add_le_add le_rfl hz.1.2)

theorem observed_inner (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (T s : ℝ) :
    Observed (product ρ T) (inner s) := by
  have h : Observed (product ρ T) Prod.snd := by
    refine ⟨measurable_snd,2,?_⟩
    filter_upwards [supports hρ T] with z hz
    exact abs_le.mpr ⟨by linarith only [hz.2.1],hz.2.2.le⟩
  exact h.mul (observed_scale ..)

theorem weighted (hf : Observed (product ρ T) f) (n : ℕ) :
    Integrable (fun z => cutoff T n z.1 * f z) (product ρ T) := by
  have h : Observed (product ρ T) (fun z => cutoff T n z.1) := by
    refine ⟨(cutoff_smooth T n).continuous.measurable.comp measurable_fst,1,?_⟩
    exact .of_forall fun z => (abs_of_nonneg (cutoff_range T n z.1).1).trans_le
      (cutoff_range T n z.1).2
  exact (h.mul hf).integrable

theorem mean_mono (hf : Observed (product ρ T) f) (hg : Observed (product ρ T) g)
    (hle : ∀ᵐ z ∂product ρ T, f z ≤ g z) (n : ℕ) : mean ρ T n f ≤ mean ρ T n g :=
  integral_mono_ae (weighted hf n) (weighted hg n) (hle.mono fun z hz =>
    mul_le_mul_of_nonneg_left hz (cutoff_range T n z.1).1)

theorem mean_add (hf : Observed (product ρ T) f) (hg : Observed (product ρ T) g) (n : ℕ) :
    mean ρ T n (fun z => f z + g z) = mean ρ T n f + mean ρ T n g := by
  simp only [mean,mul_add,integral_add (weighted hf n) (weighted hg n)]

theorem mean_sub (hf : Observed (product ρ T) f) (hg : Observed (product ρ T) g) (n : ℕ) :
    mean ρ T n (fun z => f z - g z) = mean ρ T n f - mean ρ T n g := by
  simp only [mean,mul_sub,integral_sub (weighted hf n) (weighted hg n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
