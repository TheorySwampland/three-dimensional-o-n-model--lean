module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall

/-! A signed inner reading against an arbitrary bounded outer wall
test. The price of the outer source is its integral with a single
cut, and the inner norm is the free-cube prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (box_subset)
open Stress.Fixed (prediction gibbsAverage)
open Stress.Fixed.Construction (prediction_wall wall_dependsOn)
open Delete.Source (density density_nonneg free far)
open Wall (Observable Pair rim vacuum)
open NonGaussian (betaChi)

variable {p : Pair} {s : ℕ} {b : FunctionOnSpins} {S : Set Site}

theorem Test.norm_le (h : Test S b) (σ) : ‖b σ‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (h.mem σ).1]
  exact (h.mem σ).2

theorem Test.back_integrable (h : Test (rim p.D : Set Site) b) :
    Integrable (p.back * b) vacuum :=
  p.back_integrable.mul_bdd h.measurable.aestronglyMeasurable (.of_forall h.norm_le)

theorem Test.back_depends (h : Test (rim p.D : Set Site) b) :
    DependsOn (p.back * b) (p.D : Set Site)ᶜ := by
  have hl : (rim p.D : Set Site) ⊆ (p.D : Set Site)ᶜ :=
    fun _ hx => (Finset.mem_sdiff.mp hx).2
  exact fun _ _ he => congrArg₂ (· * ·) (p.back_depends.mono hl he) (h.depends.mono hl he)

def price (p : Pair) (s : ℕ) : ℝ :=
  ∫ σ, density (4*s) σ * p.Y σ ∂vacuum

theorem price_nonneg (p : Pair) (s : ℕ) : 0 ≤ price p s :=
  integral_nonneg fun σ => mul_nonneg (density_nonneg _ _) (p.far_nonneg σ)

/-- The free norm comes from the same update as the infinite-volume
projection. This equality also holds for sign-changing readings. -/
theorem predict_eq (F : Observable) (A : Finset Site) :
    ⇑(Wall.predict A F) = gibbsAverage A F := by
  funext σ
  exact (integral_updateLaw betaChi A σ F).symm

def absolute (F : Observable) (s : ℕ) : Observable :=
  ⟨_,(Wall.predict (box (s-1)) F).continuous.abs⟩

theorem absolute_depends (hs : 1 ≤ s) (F : Observable)
    (hf : DependsOn F (box s : Set Site)) :
    DependsOn (absolute F s) (box s : Set Site) := by
  have h := (wall_dependsOn hs F.continuous.measurable hf).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)
  rw [← predict_eq] at h
  exact fun _ _ he => congrArg abs (h he)

theorem absolute_free (F : Observable) (s : ℕ) :
    (∫ σ, absolute F s σ ∂free (4*s)) = prediction F s := by
  rw [prediction_wall F.continuous.measurable,← predict_eq]
  rfl

private theorem exterior (hs : box (8*s) ⊆ p.D) : DependsOn p.Y (far (4*s)) := by
  refine p.far.mono ?_
  intro x hx
  have hi : x ∉ box (8*s) := fun h => hx (hs h)
  rw [Critical.mem_box_norm,not_le] at hi
  change 3 * (↑(4*s : ℕ) : ℝ) ≤ 2 * ‖x‖
  push_cast at *
  linarith only [hi,Nat.cast_nonneg (α := ℝ) s]

private theorem signed (hs : 1 ≤ s) (hd : box s ⊆ p.D)
    (F : Observable) (hf : DependsOn F (box s : Set Site))
    (hb : Test (rim p.D : Set Site) b) :
    |∫ σ, F σ * (p.back σ * b σ) ∂vacuum| ≤
      ∫ σ, absolute F s σ * p.Y σ ∂vacuum := by
  have hi : box (s-1) ⊆ p.D := (box_subset (by omega : s-1 ≤ s)).trans hd
  have hh := (hb.back_depends (p := p)).mono
    (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hi))
  erw [Wall.pull F (p.back_measurable.mul hb.measurable) hh (hb.back_integrable (p := p)),
    p.pull_back ((absolute_depends hs F hf).mono (Finset.coe_subset.mpr hd))]
  let G := Wall.predict (box (s-1)) F
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hb.back_integrable (p := p)).bdd_mul G.continuous.aestronglyMeasurable
      (.of_forall G.norm_coe_le_norm)).abs
    (p.back_integrable.bdd_mul (absolute F s).continuous.aestronglyMeasurable
      (.of_forall (absolute F s).norm_coe_le_norm)) ?_)
  intro σ
  change |G σ * (p.back σ * b σ)| ≤ |G σ| * p.back σ
  rw [abs_mul,abs_of_nonneg (mul_nonneg (p.back_nonneg σ) (hb.mem σ).1)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (p.back_nonneg σ) (hb.mem σ).2) (abs_nonneg _)

theorem dual (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ {s : ℕ} {p : Pair}, 1 ≤ s → box (8*s) ⊆ p.D →
      ∀ F : Observable, DependsOn F (box s : Set Site) →
        ∀ b, Test (rim p.D : Set Site) b →
        |∫ σ, F σ * (p.back σ * b σ) ∂vacuum| ≤ C * prediction F s * price p s := by
  obtain ⟨C,hC,h⟩ := Delete.Source.joint ht
  refine ⟨C,hC,?_⟩
  intro s p hs hd F hf b hb
  refine (signed hs ((box_subset (by omega : s ≤ 8*s)).trans hd) F hf hb).trans ?_
  rw [← absolute_free]
  exact h (by omega : 4 ≤ 4*s) (absolute F s) p.Y
    ((absolute_depends hs F hf).mono (Finset.coe_subset.mpr (box_subset (by omega))))
    (exterior hd) (fun _ => abs_nonneg _) p.far_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
