module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Raw
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Receipt
import Mathlib.Tactic.Linarith

/-! Both terms at the terminal opening are tested on one product
space. The unequal-radius endpoint has the same angular integrability
as the physical shoulder pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open MeasureTheory Real Set Filter StatisticalMechanics
open UniqueCFT.Geometry (Observed)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Probe
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a b w : ℝ}
    {ρ : ProbabilityMeasure ℝ}

private theorem first_observed {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : Measure ℝ} [IsProbabilityMeasure σ] {f : ℝ × ℝ → ℝ}
    (h : Observed (μ.prod σ) (fun z => f z.1)) : Observed μ f := by
  obtain ⟨hm,C,hC⟩ := h
  refine ⟨hm.comp (measurable_id'.prodMk (measurable_const (a := (0:ℝ)))),C,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hC] with z hz
  exact hz.exists.choose_spec

theorem transfer_observed (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hb : b ∈ Ioc (0:ℝ) (1/16)) (T s : ℝ) :
    Observed (product ρ T)
      (fun z => Change.transfer (entropy ν) b (inner s z) (scale s z)) := by
  exact first_observed (σ := ρ.toMeasure) (Change.transfer_joint hν hρ T s ρ.toMeasure
    (b := fun _ => b) measurable_const (.of_forall fun _ => hb))

theorem transfer_integrable (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hw : w ∈ Ioc (0:ℝ) (1/32)) (T s : ℝ) (n : ℕ) :
    IntervalIntegrable (fun b => test ρ T n s (Change.transfer (entropy ν) b)) volume w (2*w) := by
  let σ := volume.restrict (Ioc w (2*w))
  let μ := (product ρ T).prod σ
  have hb : ∀ᵐ z ∂μ, z.2 ∈ Ioc (0:ℝ) (1/16) := by
    have h : ∀ᵐ z ∂μ, z.2 ∈ Ioc w (2*w) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    exact h.mono fun _ hz => ⟨hw.1.trans hz.1,by linarith only [hz.2,hw.2]⟩
  have he := Change.transfer_joint hν hρ T s σ measurable_snd hb
  have hwt : Observed μ (fun z => Potential.cutoff T n z.1.1) :=
    ⟨(Potential.cutoff_smooth T n).continuous.measurable.comp measurable_fst.fst,1,
      .of_forall fun z => (abs_of_nonneg (Potential.cutoff_range T n z.1.1).1).trans_le
        (Potential.cutoff_range T n z.1.1).2⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hw.1] : w ≤ 2*w)]
  exact (hwt.mul he).integrable.integral_prod_right

theorem observed (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hb : b ∈ Ioc (0:ℝ) (1/16)) (ha : 0 ≤ a)
    (T : ℝ) (n : ℕ) (t : ℕ → ℝ) (i : ℕ) :
    Observed (product ρ T)
      (fun z => error (entropy ν) b a (inner (t i) z) (scale (t i) z)) ∧
      test ρ T n (t i) (error (entropy ν) b a) =
        middle (entropy ν) ρ T n t 0 i +
          test ρ T n (t i) (shoulders (entropy ν) b a) -
          test ρ T n (t i) (Change.transfer (entropy ν) b) := by
  have hs := Plane.strip hν
  have hρ' : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
    hρ.mono fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
  have hR := observed_inner hρ' T (t i)
  have hr := observed_scale ρ T (t i)
  have hu := impulse_observed (entropy ν) hR hr
  have hc := central_observed hs hR hr (half_pos pi_pos).le
  have hh := Chord.observed_shoulders hs hρ' ha b T (t i)
  have ht := transfer_observed hν hρ hb T (t i)
  refine ⟨(((hu.sub hc).add hh).sub ht),?_⟩
  unfold middle test
  rw [← mean_sub hu hc,← mean_add (hu.sub hc) hh,← mean_sub ((hu.sub hc).add hh) ht]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative
