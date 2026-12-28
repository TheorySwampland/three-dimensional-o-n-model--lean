module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ExteriorProduct

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WeightedScore

/-! Pass a single fixed exterior experiment to a bounded magnetic
observable. The error is transferred only on the continuum side.
The resulting lattice test has the exact prescribed exterior support. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
  {I : Type*} {g : Sheet h l j t I} {x : Ω → I → ℝ}
  {L B H J R : ι → Set Site} {ρ : ι → Measure Spin}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)

variable {V : Set (Point 2)}
  {F : Decision I}

def FixedExterior (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (g : Sheet h l j t I) (V : Set (Point 2)) (ρ : ι → Measure Spin)
    (M : ProbabilityMeasure Ω) (x : Ω → I → ℝ) (z : Ω → Field 2) : Prop :=
  ∀ (F : Decision I) (G : Decision (Exterior.Window V)),
    Tendsto (fun i => ∫ σ, g.score F i σ * outside h G (j i) σ ∂ρ i) l
      (𝓝 (∫ ξ, F.read (x ξ) * exteriorTest G (z ξ) ∂M.toMeasure))

theorem FixedExterior.track (hf : FixedExterior h l j g V ρ M x z)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : Measurable x) (hz : Measurable z) (hm : M.toMeasure.map z ≪ Q.toMeasure)
    (hy : ProjectsField h l j Y y) (hs : Seen Q V y) (F : Decision I) :
    ∃ W : ι → Reading, (∀ i, Valid (W i)) ∧
      (∀ i, DependsOn (W i) (location (Window.mesh h (j i)) ⁻¹' V)) ∧
      ProjectsField h l j W y ∧ Tendsto (fun i => ∫ σ, g.score F i σ * W i σ ∂ρ i) l
        (𝓝 (∫ ξ, F.read (x ξ) * y (z ξ) ∂M.toMeasure)) := by
  let T := fun i (W : Reading) => ∫ σ, g.score F i σ * W σ ∂ρ i
  let r := ∫ ξ, F.read (x ξ) * y (z ξ) ∂M.toMeasure
  suffices hfit : ∀ ε > (0:ℝ), ∃ G : Decision (Exterior.Window V),
      (∫ ω, |y ω - exteriorTest G ω| ∂Q.toMeasure) < ε ∧
      ∀ᶠ i in l, |T i (outside h G (j i)) - r| < ε by
    obtain ⟨W,hw,hd,ha,he⟩ := Patch.track h hν hS hj hy.integrable hfit
    exact ⟨W,hw,hd,ha.weak hν hS hj hw hy.1 hy.2.1,he⟩
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := small_integral hm (half_pos hε)
  obtain ⟨G,hg⟩ := hs.score hy.1 hy.2.1 (lt_min hδ hε)
  have hi : Integrable (y ∘ z) M.toMeasure :=
    .of_bound (hy.1.comp hz).aestronglyMeasurable 1 (.of_forall fun ξ =>
      (Real.norm_of_nonneg (hy.2.1 _).1).trans_le (hy.2.1 _).2)
  have hi' : Integrable (exteriorTest G ∘ z) M.toMeasure :=
    (integrable_map_measure (exteriorTest G).continuous.measurable.aestronglyMeasurable
      hz.aemeasurable).mp ((exteriorTest G).integrable _)
  have hh := (hy.1.fun_sub (exteriorTest G).continuous.measurable).abs
  have hu := hd _ hh (fun ω => ⟨abs_nonneg _,abs_le.mpr (by
    have h₁ := hy.2.1 ω
    have h₂ : exteriorTest G ω ∈ Set.Icc (0:ℝ) 1 := G.bound _
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2])⟩) (hg.trans_le (min_le_left ..))
  rw [integral_map hz.aemeasurable hh.aestronglyMeasurable] at hu
  have hv := (weighted_error hi hi' (F.measurable.comp hx) (fun _ => F.bound _)).trans_lt hu
  simp only [Function.comp_apply,mul_comm _ (F.read _)] at hv
  rw [abs_sub_comm] at hv
  refine ⟨G,hg.trans_le (min_le_right ..),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hf F G) _ (half_pos hε)] with i hi
  rw [Real.dist_eq] at hi
  exact (abs_sub_le ..).trans_lt ((add_lt_add hi hv).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
