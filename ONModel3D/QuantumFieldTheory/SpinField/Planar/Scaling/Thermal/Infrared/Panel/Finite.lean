module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Mismatch

/-! # A finite family that predicts in either direction

Choose one sequence of panels first. The set of marks to
approximate consists of all smoothed readings of this sequence.
Conditioning on the entire lattice preserves their pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel

open Critical Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics
open White.Predict (Coord vector continuous_vector)
open Gap.Report (Test)
open Planar.Recovery (location)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ℕ → ProbabilityMeasure Ω} {a z : ℕ → Spacing} {A B : ℕ → Finset Site}
    {S : LatticeFamily} {D : Set (Point 2)} {d : ℝ}

def Predicts (μ : ProbabilityMeasure Ω) {N : ℕ} (F : Fin N → Ω → ℝ)
    (U V : Finset Site) (ε : ℝ) : Prop :=
  ∀ X : Ω → ℝ, Test X 1 → DependsOn X (V : Set Site) → ∃ j : Fin N,
    ∀ Z : Ω → ℝ, Test Z 1 → DependsOn Z (U : Set Site) →
      |(∫ σ, Z σ * X σ ∂μ.toMeasure) - ∫ σ, Z σ * F j σ ∂μ.toMeasure| ≤ ε

private theorem multiply_error {μ : ProbabilityMeasure Ω} {Z U V : Ω → ℝ}
    (hz : Test Z 1) (hu : Test U 1) (hv : Test V 1) :
    |(∫ σ, Z σ * U σ ∂μ.toMeasure) - ∫ σ, Z σ * V σ ∂μ.toMeasure| ≤
      ∫ σ, |U σ - V σ| ∂μ.toMeasure := by
  have h₁ := (hz.mul hu).integrable μ.toMeasure
  have h₂ := (hz.mul hv).integrable μ.toMeasure
  rw [← integral_sub h₁ h₂]
  refine (abs_integral_le_integral_abs ..).trans ?_
  refine integral_mono (h₁.sub h₂).abs
    ((hu.integrable _).sub (hv.integrable _)).abs fun σ => ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hz.2 _)

private theorem transfer {μ : ProbabilityMeasure Ω} {U V : Finset Site} {N : ℕ}
    {W : Fin N → Ω → ℝ} {X : ℝ} {Y : Ramp.Panel}
    (hY : Reads μ X Y U V (d/2)) (hw : ∀ j, Test (W j) 1)
    (hg : ∀ q : Gaussian.Table (Coord Y) → ℝ, Test q 1 →
      ∃ (H : Ω → ℝ) (j : Fin N), Test H 1 ∧
        Planar.Recovery.Prediction.Represents μ Set.univ (Gaussian.smooth q ∘ vector X Y) H ∧
        (∫ σ, |H σ - W j σ| ∂μ.toMeasure) ≤ d/2) :
    Predicts μ W U V d := by
  intro F hf hF
  obtain ⟨q,hq,h⟩ := hY F hf hF
  obtain ⟨H,j,hH,hr,hl⟩ := hg q hq
  refine ⟨j,fun Z hz hZ => ?_⟩
  have he := hr Z hz (fun _ _ h => hZ fun i _ => h i (Set.mem_univ _))
  simp only [Function.comp_apply,mul_comm _ (Z _)] at he
  refine (abs_sub_le _ (∫ σ, Z σ * Gaussian.smooth q (vector X Y σ) ∂μ.toMeasure) _).trans ?_
  rw [← add_halves d]
  exact add_le_add (h Z hz hZ) (by rw [he]; exact (multiply_error hz hH (hw j)).trans hl)

private theorem exact_panel (Y : Ramp.Panel) (b : Spacing) (μ : ProbabilityMeasure Ω)
    (q : Gaussian.Table (Coord Y) → ℝ) (hq : Test q 1) (hd : 0 < d) :
    let F := Gaussian.smooth q ∘ vector (Planar.Recovery.Panel.mass μ b) Y
    ∃ (Z : Ω → ℝ) (g : Gaussian.Table (Coord Y) → ℝ),
      Test Z 1 ∧ Planar.Recovery.Prediction.Represents μ Set.univ F Z ∧ Test g 1 ∧
      (∫ σ, |Z σ - Gaussian.smooth g (vector (Planar.Recovery.Panel.mass μ b) Y σ)|
        ∂μ.toMeasure) ≤ d := by
  intro F
  refine ⟨F,q,(Gaussian.smooth_test hq).comp (continuous_vector _ _).measurable,
    fun _ _ _ => rfl,hq,?_⟩
  simpa only [F,Function.comp_apply,sub_self,abs_zero,integral_zero] using hd.le

theorem Measured.finite (h : Measured ν a A B) (hd : 0 < d)
    (hD : {x : Point 2 | 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 9} ⊆ D) (hS : IsRawField S)
    (hs : ∀ U Tests, Moving.Noisy ν D a U Tests → Moving.Finite D ν S z a U Tests) :
    ∃ N : ℕ, ∃ C : Fin N → Moving.Cylinder D, ∀ᶠ i : ℕ in atTop,
      let W := fun j σ => (C j).value ((z i).val • S (a i) σ)
      Predicts (ν i) W (A i) (B i) d ∧ Predicts (ν i) W (B i) (A i) d := by
  have hp := half_pos hd
  obtain ⟨M,hM,hm⟩ := h (d/2) hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  choose Y hY using fun i => hN (max N i) (le_max_left _ _)
  let X i := Planar.Recovery.Panel.mass (ν i) (a i)
  let Tests (i : ℕ) (F : Ω → ℝ) := ∃ q : Gaussian.Table (Coord (Y i)) → ℝ,
    Test q 1 ∧ F = Gaussian.smooth q ∘ vector (X i) (Y i)
  have ht : Moving.Noisy ν D a (fun _ => Set.univ) Tests := by
    intro ε hε
    refine ⟨{x | 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 9},M,?_,hD,hM,?_⟩
    · exact (isCompact_closedBall (0 : Point 2) 9).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun x hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2))
    filter_upwards [eventually_ge_atTop N] with i hi
    have hu := hY i
    rw [max_eq_right hi] at hu
    refine ⟨Y i,hu.1,hu.2.1,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact exact_panel (Y i) (a i) (ν i) q hq hε
  obtain ⟨m,C,hc⟩ := hs _ _ ht _ hp
  refine ⟨m,C,?_⟩
  filter_upwards [hc,eventually_ge_atTop N] with i hc' hi
  have hu := hY i
  rw [max_eq_right hi] at hu
  let W := fun j σ => (C j).value ((z i).val • S (a i) σ)
  have hw (j) : Test (W j) 1 := by
    refine ⟨(C j).read.continuous.measurable.comp (Measurable.of_eval fun k => ?_),
      fun _ => (C j).bound _⟩
    exact (continuous_eval_const ((C j).test k)).measurable.comp
      (lattice_scaled hS (fun _ => z i) (a i)).1
  exact ⟨transfer hu.2.2.1 hw (fun q hq => hc' _ ⟨q,hq,rfl⟩),
    transfer hu.2.2.2 hw (fun q hq => hc' _ ⟨q,hq,rfl⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel
end
