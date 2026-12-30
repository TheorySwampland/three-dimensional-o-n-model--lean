module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Detect
import Mathlib.Tactic.Positivity

/-! Compute the detector on a finite driven sequence. On the unforced
solutions it tends to an invertible coordinate map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Finset Real Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Recursion (Moving delay_summable)
open scoped Topology
open scoped Ring

variable {X E σ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter σ} {K : σ → ℕ} {γ c C δ L : ℝ}
    {V : σ → ℤ → ℕ → E →L[ℝ] E} {U : ℕ → E →L[ℝ] E}
    {J : σ → ℕ → ℕ → E →L[ℝ] X} {H : ℕ → ℕ → E →L[ℝ] X}
    (d : Window l K V X)

namespace Window

def measure (J : σ → ℕ → ℕ → E →L[ℝ] X) (s : σ) : Source X E (K s) →L[ℝ] X :=
  ∑ j ∈ range (K s), ∑ k ∈ range (j+K s), (J s j k).comp (d.solve s ((j:ℤ)-1-k))

theorem measure_apply (s : σ) (f : Source X E (K s)) :
    d.measure J s f = Sensor.response (K s) (J s) (fun j => d.solve s j f) := by
  simp only [measure,_root_.sum_apply,ContinuousLinearMap.comp_apply,Sensor.response]

def detector (J : σ → ℕ → ℕ → E →L[ℝ] X) (s : σ) : X →L[ℝ] X :=
  (d.measure J s).comp (ContinuousLinearMap.inl ℝ X _)

theorem detector_apply (s : σ) (x : X) : d.detector J s x = d.measure J s (x,0) := rfl

theorem measure_bound (hJ : Sensor.Kernel l K J H δ L)
    (hγ : γ ∈ Set.Ioo (0:ℝ) d.ρ) (hδ : γ < δ) :
    ∃ B ≥ (0:ℝ), ∀ᶠ s in l, ∀ f : Source X E (K s),
      ‖d.measure J s f‖ ≤ B * ‖tilt X E (interval (K s)) (-γ) f‖ := by
  obtain ⟨B,hB,hb⟩ := d.bound γ hγ
  refine ⟨Sensor.cost L δ γ * B,mul_nonneg (Sensor.cost_nonneg hJ.pos hδ) hB.le,?_⟩
  filter_upwards [hJ.bound,hb] with s hj hs f
  rw [measure_apply,mul_assoc]
  exact Sensor.bounded hγ.1.le hδ hJ.pos (by positivity) hj fun j _ => (hs f).1 j

theorem detector_limit [CompleteSpace X] (hδ : 0 < δ) (hJ : Sensor.Kernel l K J H δ L)
    (x : X) : Tendsto (fun s => d.detector J s x) l (𝓝 (Sensor.law H (d.pin x))) := by
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (lt_min d.positive hδ)
  obtain ⟨B,hB,hb⟩ := d.bound γ ⟨hγ,hγ'.trans_le (min_le_left _ _)⟩
  simp_rw [detector_apply,measure_apply]
  refine hJ.read hγ.le (hγ'.trans_le (min_le_right _ _))
    (mul_nonneg hB.le (norm_nonneg x)) ?_ (d.limit x)
  filter_upwards [hb] with s hs j _
  have ht := (hs (x,0)).1 j
  rw [tilt_pure] at ht
  exact ht

theorem calibration [l.NeBot] [CompleteSpace E] [CompleteSpace X] [FiniteDimensional ℝ X]
    (hc : 0 < c) (hV : Moving l K V U c C)
    (hδ : 0 < δ) (hJ : Sensor.Kernel l K J H δ L) (hs : Sensor.Separates U H) :
    ∃ e : X ≃L[ℝ] X, (∀ x, e x = Sensor.law H (d.pin x)) ∧
      Tendsto (fun s => (d.detector J s)⁻¹ʳ) l (𝓝 e.symm.toContinuousLinearMap) ∧
      ∀ᶠ s in l, ∀ x, d.detector J s ((d.detector J s)⁻¹ʳ x) = x := by
  refine regular (d.detector_limit hδ hJ) fun x hx => ?_
  by_contra hn
  have he : d.pin x ≠ 0 := fun h => hn (d.injective (h.trans (map_zero d.pin).symm))
  exact hs _ he (d.fixed hc hV x) hx

end Window
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
