module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-!
# Even readings and approximation with a prescribed bound

The common angle reflection is spin conjugation. Approximation uses
both the original law and its reflected image, without assuming that
the exterior filling preserves the symmetry.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter
open scoped Topology

variable {X : Observable} {S Ω : Finset Site} {C : ℝ}

def mirror : SpinConfiguration 2 ≃ₜ SpinConfiguration 2 := rotateConfig XY.spinConjugation

def IsEven (X : Observable) : Prop := ∀ σ, X (mirror σ) = X σ

theorem mirror_point (σ : SpinConfiguration 2) (x : Site) :
    XY.point (mirror σ x) = (XY.point (σ x))⁻¹ := XY.point_conjugation _

theorem mirror_mirror (σ : SpinConfiguration 2) : mirror (mirror σ) = σ := by
  funext x
  apply XY.point.injective
  rw [mirror_point, mirror_point, inv_inv]

theorem mirror_support (hx : DependsOn X (S : Set Site)) : DependsOn (X ∘ mirror) (S : Set Site) := by
  intro σ τ e
  refine hx fun i hi => XY.point.injective ?_
  rw [mirror_point, mirror_point, e i hi]

theorem sample_even (he : IsEven X) (hx : DependsOn X (Ω : Set Site)) :
    EvenReading (sample Ω X) := by
  intro z
  let σ := fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z)
  refine Eq.trans ?_ (he σ)
  apply hx
  intro x h
  apply XY.point.injective
  rw [mirror_point, fillRegion, dite_eq_left (show x ∈ Ω from h)]
  have hf : σ x = XY.point.symm (z ⟨x,h⟩) := dite_eq_left (show x ∈ Ω from h)
  rw [hf, Homeomorph.apply_symm_apply]
  exact XY.point.apply_symm_apply _

def reflectMean (X : Observable) : Observable := fun σ => (X σ + X (mirror σ)) / 2

theorem reflectMean_even (X : Observable) : IsEven (reflectMean X) := by
  intro σ
  rw [reflectMean, reflectMean, mirror_mirror, add_comm]

theorem reflectMean_support (hx : DependsOn X (S : Set Site)) :
    DependsOn (reflectMean X) (S : Set Site) := by
  intro σ τ e
  exact congrArg (· / 2) (congrArg₂ (· + ·) (hx e) (mirror_support hx e))

theorem reflectMean_bound (hc : ∀ σ, |X σ| ≤ C) (σ : SpinConfiguration 2) :
    |reflectMean X σ| ≤ C := by
  rw [reflectMean, abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2), div_le_iff₀ zero_lt_two, mul_two]
  exact (abs_add_le _ _).trans (add_le_add (hc _) (hc _))

private def clip (C x : ℝ) := min C (max (-C) x)

private theorem clip_le (hc : 0 ≤ C) (x : ℝ) : |clip C x| ≤ C :=
  abs_le.mpr ⟨le_min (neg_le_self hc) (le_max_left _ _), min_le_left _ _⟩

theorem approximate (μ ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : Measurable X) (hx : DependsOn X (S : Set Site)) (hb : ∀ σ, |X σ| ≤ C) :
    ∃ g : ℕ → Observable, (∀ n, Continuous (g n)) ∧ (∀ n, DependsOn (g n) (S : Set Site)) ∧
      (∀ n σ, |g n σ| ≤ C) ∧
      (∀ᵐ σ ∂μ.toMeasure, Tendsto (fun n => g n σ) atTop (𝓝 (X σ))) ∧
      (∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => g n σ) atTop (𝓝 (X σ))) := by
  obtain ⟨_, g, hc, hs, _, h₁, h₂⟩ := approx μ ν ⟨hX, C, hb⟩ hx
  have hu : Continuous (clip C) := continuous_const.min (continuous_const.max continuous_id)
  have ht (σ) (he : Tendsto (fun n => g n σ) atTop (𝓝 (X σ))) :
      Tendsto (fun n => clip C (g n σ)) atTop (𝓝 (X σ)) := by
    have hh := abs_le.mp (hb σ)
    have hi := (hu.tendsto _).comp he
    rwa [show clip C (X σ) = X σ from
      (congrArg (min C) (max_eq_right hh.1)).trans (min_eq_right hh.2)] at hi
  exact ⟨fun n => clip C ∘ g n, fun _ => hu.comp (hc _),
    fun n _ _ e => congrArg (clip C) (hs n e),
    fun _ _ => clip_le ((abs_nonneg _).trans (hb (exterior 0))) _, h₁.mono ht, h₂.mono ht⟩

theorem approximate_even (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hX : Measurable X) (hx : DependsOn X (S : Set Site)) (hb : ∀ σ, |X σ| ≤ C) (he : IsEven X) :
    ∃ g : ℕ → Observable, (∀ n, Continuous (g n)) ∧ (∀ n, DependsOn (g n) (S : Set Site)) ∧
      (∀ n σ, |g n σ| ≤ C) ∧ (∀ n, IsEven (g n)) ∧
      (∀ᵐ σ ∂μ.toMeasure, Tendsto (fun n => g n σ) atTop (𝓝 (X σ))) := by
  obtain ⟨g,hc,hs,hb',h₁,h₂⟩ := approximate μ (μ.map mirror) hX hx hb
  refine ⟨fun n => reflectMean (g n), fun n =>
    ((hc n).add ((hc n).comp mirror.continuous)).div_const _, fun _ => reflectMean_support (hs _),
    fun _ => reflectMean_bound (hb' _), fun _ => reflectMean_even _, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map] at h₂
  filter_upwards [h₁, ae_of_ae_map mirror.measurable.aemeasurable h₂] with σ ha hb
  have h := (ha.add hb).div_const (2:ℝ)
  rwa [he σ, add_self_div_two] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
