module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Aligned
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Critical MeasureTheory Observation QFTInfra.Foundation
open Recovery.Letter
open StatisticalMechanics PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p ψ : RealTest}
  {x : ℝ} {L : ℕ}

private theorem sample_sum (hS : IsRawField S) (j : Fin 2) (f : RealTest)
    (x : ℝ) (σ : SpinConfiguration 2) :
    HasSum (fun z : Site => (Speed.spacing x).val^3 *
      (f (latticePoint (Speed.spacing x).val z) * (σ z).val j)) (sample S j f x σ) := by
  apply ((hS (Speed.spacing x)).2 σ (componentTest (N := 2) j f)).congr_fun
  intro z
  rw [mul_one, inner_componentTest (N := 2) j f]
  rfl

private theorem outside_quarter (hx : Real.exp x ≤ 4 * (L : ℝ)) {z : Site}
    (hz : z ∉ box L) : 1/4 < ‖latticePoint (Speed.spacing x).val z‖ := by
  have hn : (L : ℝ) < ‖z‖ := lt_of_not_ge (fun h => hz (mem_box_norm.mpr h))
  have hb := mul_le_mul_of_nonneg_left hx (Real.exp_pos (-x)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hb
  have ht := mul_lt_mul_of_pos_left hn (Real.exp_pos (-x))
  rw [norm_sample_site]
  change 1/4 < Real.exp (-x) * ‖z‖
  linarith only [hb, ht]

private theorem sample_support (hS : IsRawField S) {f : RealTest}
    (hf : ∀ u, 1/4 < ‖u‖ → f u = 0) (hx : Real.exp x ≤ 4 * (L : ℝ)) (j : Fin 2) :
    DependsOn (sample S j f x) (box L : Set Site) := by
  intro σ τ he
  rw [← (sample_sum hS j f x σ).tsum_eq, ← (sample_sum hS j f x τ).tsum_eq]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ box L
  · rw [he z hz]
  · rw [hf _ (outside_quarter hx hz), zero_mul, zero_mul]

private theorem input_support_of_lt (hS : IsRawField S) {f : RealTest}
    (hf : ∀ u, 1/4 < ‖u‖ → f u = 0) (hx : Real.exp x ≤ 4 * (L : ℝ))
    (d : Spacing) (j : Fin 2) : DependsOn (Seed.input ν S p d j f x) (box L : Set Site) := by
  intro σ τ he
  unfold Seed.input
  rw [sample_support hS hf hx j he]

theorem input_support (hS : IsRawField S) (hψ : ∀ u, 1/4 ≤ ‖u‖ → ψ u = 0)
    (hx : Real.exp x ≤ 4 * (L : ℝ)) (d : Spacing) (j : Fin 2) :
    DependsOn (Seed.input ν S p d j ψ x) (box L : Set Site) :=
  input_support_of_lt hS (fun u hu => hψ u hu.le) hx d j

theorem velocity_support (hS : IsRawField S) (hψ : ∀ u, 1/4 ≤ ‖u‖ → ψ u = 0)
    (hx : Real.exp x ≤ 4 * (L : ℝ)) (d : Spacing) (j : Fin 2) :
    DependsOn (Seed.velocity ν S p d j ψ x) (box L : Set Site) := by
  have hs : tsupport ⇑ψ ⊆ {u | ‖u‖ ≤ 1/4} := by
    refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const)
    intro u hu
    exact le_of_not_gt fun h => hu (hψ u h.le)
  have hg (u : Point 2) (hu : 1/4 < ‖u‖) : generator ψ u = 0 :=
    image_eq_zero_of_notMem_tsupport fun hz => hu.not_ge (hs (generator_tsupport ψ hz))
  intro σ τ he
  unfold Seed.velocity
  rw [input_support hS hψ hx d j he, input_support_of_lt hS hg hx d j he]

private theorem quarter_le_rounded (hx : 4 ≤ Real.exp x) :
    Real.exp x ≤ 4 * (roundedRadius (Real.exp x) : ℝ) := by
  have h := (abs_le.mp (round_width (Real.exp_nonneg x))).1
  change -1 ≤ (↑(2 * roundedRadius (Real.exp x) + 1 : ℕ) : ℝ) - Real.exp x at h
  push_cast at h
  linarith only [h, hx]

theorem rounded_input_support (hS : IsRawField S) (hψ : ∀ u, 1/4 ≤ ‖u‖ → ψ u = 0)
    (hx : 4 ≤ Real.exp x) (d : Spacing) (j : Fin 2) :
    DependsOn (Seed.input ν S p d j ψ x) (box (roundedRadius (Real.exp x)) : Set Site) :=
  input_support hS hψ (quarter_le_rounded hx) d j

theorem rounded_velocity_support (hS : IsRawField S) (hψ : ∀ u, 1/4 ≤ ‖u‖ → ψ u = 0)
    (hx : 4 ≤ Real.exp x) (d : Spacing) (j : Fin 2) :
    DependsOn (Seed.velocity ν S p d j ψ x) (box (roundedRadius (Real.exp x)) : Set Site) :=
  velocity_support hS hψ (quarter_le_rounded hx) d j

theorem input_color (hS : IsRawField S) {g : Tag.Color} {U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2}
    (hg : g.Acts U) (d : Spacing) (j : Fin 2) (f : RealTest) (x : ℝ) (σ : SpinConfiguration 2) :
    Seed.input ν S p d j f x (rotateConfig U σ) =
      g.value j (Seed.input ν S p d (g.perm j) f x σ) := by
  have hspin (z : Site) : ((rotateConfig U σ) z).val j = g.value j ((σ z).val (g.perm j)) :=
    hg (σ z).val j
  have hs : sample S j f x (rotateConfig U σ) = g.value j (sample S (g.perm j) f x σ) := by
    rw [← (sample_sum hS j f x _).tsum_eq, ← (sample_sum hS (g.perm j) f x σ).tsum_eq]
    cases h : g.negative j
    · simp only [Tag.Color.value, h, Bool.false_eq_true, ite_false] at hspin ⊢
      exact tsum_congr fun z => by rw [hspin z]
    · simp only [Tag.Color.value, h, ite_true] at hspin ⊢
      rw [← tsum_neg]
      exact tsum_congr fun z => by rw [hspin z, mul_neg, mul_neg]
  simp only [Seed.input, hs]
  unfold Tag.Color.value
  split <;> ring

theorem velocity_color (hS : IsRawField S) {g : Tag.Color} {U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2}
    (hg : g.Acts U) (d : Spacing) (j : Fin 2) (f : RealTest) (x : ℝ) (σ : SpinConfiguration 2) :
    Seed.velocity ν S p d j f x (rotateConfig U σ) =
      g.value j (Seed.velocity ν S p d (g.perm j) f x σ) := by
  simp only [Seed.velocity, input_color hS hg d j (generator f) x σ, input_color hS hg d j f x σ]
  unfold Tag.Color.value
  split <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
