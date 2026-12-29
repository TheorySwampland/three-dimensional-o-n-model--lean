module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Separate
import Mathlib.Tactic.Linarith

/-! Replace a local insertion by its signed prediction, then bound the
absolute prediction against distant tests by its free first moment.
The constants do not depend on the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {s : ℕ} {x : Site} {F H : Observable}

private theorem away {B : Finset Site}
    (hb : ∀ y ∈ B, 8 * (s : ℝ) ≤ ‖y - (0 : Site)‖) :
    ∀ u ∈ rim s, ∀ v ∈ box s ∪ B, (s : ℝ) ≤ ‖u - v‖ := by
  intro u hu v hv
  have hd := mem_rim.mp hu
  rcases Finset.mem_union.mp hv with hv | hv
  · linarith [norm_sub_norm_le u v, Critical.mem_box_norm.mp hv]
  · have hi := hb _ hv
    rw [sub_zero] at hi
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le v u, Nat.cast_nonneg (α := ℝ) s]

private theorem disjoint_rim (hs : 1 ≤ s) {B : Finset Site}
    (hb : ∀ y ∈ B, 8 * (s : ℝ) ≤ ‖y - (0 : Site)‖) :
    Disjoint (rim s) (box s ∪ B) := by
  refine Finset.disjoint_left.mpr fun u hu hv => ?_
  have h := away hb u hu u hv
  rw [sub_self, norm_zero] at h
  exact (not_le.mpr (by positivity : (0 : ℝ) < s)) h

private theorem no_update (hs : 1 ≤ s) (hh : Far s 0 H) (σ : SpinConfiguration 2)
    (η : Pattern 2 (box (4 * s))) :
    H (fillRegion (box (4 * s)) σ η) = H σ := by
  obtain ⟨_, B, hd, hb⟩ := hh
  apply hd
  intro y hy
  refine dite_eq_right (fun hm => ?_)
  have h₁ := hb y hy
  rw [sub_zero] at h₁
  have h₂ := Critical.mem_box_norm.mp hm
  push_cast at h₂
  linarith [show (0 : ℝ) < s by positivity]

theorem centered (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν → ∀ s : ℕ,
        1 ≤ s → ∀ (F H : Observable),
      Continuous F → DependsOn F (box s : Set Site) → (∀ σ, 0 ≤ F σ) →
      Far s 0 H → (∀ σ, 0 ≤ H σ) →
      (∫ σ, F σ * H σ ∂ν.toMeasure) ≤
        C * (∫ σ, F σ ∂(freeCube β s).toMeasure) *
          ∫ σ, factor β ν (cuts s) σ * H σ ∂ν.toMeasure := by
  obtain ⟨M,_,h⟩ := uniform_separated ht 5 (by norm_num)
  refine ⟨Real.exp (2 * M), Real.exp_pos _, ?_⟩
  intro β ν hν s hs F H hf hd hp hh hq
  obtain ⟨B, he, hb⟩ := hh.2
  have hu := h s (by positivity) 0 (rim s) (box s ∪ B)
    (fun u hu => by rw [sub_zero]; exact (mem_rim.mp hu).2) (away hb)
  have hm : DependsOn (fun σ => F σ * H σ) (↑(box s ∪ B) : Set Site) := by
    intro σ τ h
    exact congrArg₂ (· * ·) (hd (fun i hi => h i (Finset.mem_union_left _ hi)))
      (he (fun i hi => h i (Finset.mem_union_right _ hi)))
  refine (integral_upper hν (cuts_rim hs) (disjoint_rim hs hb) hu (hf.fun_mul hh.1)
    (fun σ => mul_nonneg (hp σ) (hq σ)) hm).trans_eq ?_
  have hg := integral_cut_free hν hf (hd.mono (Finset.coe_subset.mpr
    (Angle.box_le_box (show s ≤ 4 * s by omega)))) hh.1 (no_update hs hh)
  rw [cuts, hg, mul_assoc]
  rfl

/-- The conditional prediction on the wall of the smaller cube. -/
def predict (β : ℝ) (s : ℕ) (Z : Observable) : Observable := gibbsAverage β (box (s - 1)) Z

theorem predict_continuous (s : ℕ) (hf : Continuous F) : Continuous (predict β s F) :=
  continuous_update_reading β (box (s - 1)) ⟨F, hf⟩

theorem predict_depends (hs : 1 ≤ s) (hf : Continuous F) (hd : DependsOn F (box s : Set Site)) :
    DependsOn (predict β s F) (box s : Set Site) :=
  (wall_dependsOn hs hf.measurable hd).mono (Finset.coe_subset.mpr Finset.sdiff_subset)

theorem replace (hν : Row β ν) (hs : 1 ≤ s)
    (hf : Continuous F) (hh : Far s x H) :
    (∫ σ, F (shift x σ) * H σ ∂ν.toMeasure) =
      ∫ σ, predict β s F (shift x σ) * H σ ∂ν.toMeasure :=
  integral_wall_mul hν x (.of_continuous hf) (.of_continuous hh.1) (hh.outside hs)

theorem insertion (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν → ∀ s : ℕ,
        1 ≤ s → ∀ (x : Site) (F H : Observable),
      Continuous F → DependsOn F (box s : Set Site) → Far s x H → (∀ σ, 0 ≤ H σ) →
      (∫ σ, |predict β s F (shift x σ)| * H σ ∂ν.toMeasure) ≤
        C * prediction β F s * ∫ σ, factor β ν (localCut s x) σ * H σ ∂ν.toMeasure := by
  obtain ⟨C,hC,h⟩ := centered ht
  refine ⟨C,hC,?_⟩
  intro β ν hν s hs x F H hf hd hh hp
  have h₁ := predict_continuous (β := β) s hf
  have hu : DependsOn (fun σ => |predict β s F σ|) (box s : Set Site) :=
    fun _ _ he => congrArg (fun t : ℝ => |t|) (predict_depends hs hf hd he)
  have he := h β ν hν s hs _ _ h₁.abs hu (fun _ => abs_nonneg _) hh.center (fun _ => hp _)
  have hi := integral_translate_mul (X := fun σ => |predict β s F σ|) (H := H)
    hν x (.of_continuous h₁.abs) (.of_continuous hh.1)
  have hj := integral_translate_mul (X := factor β ν (cuts s)) (H := H) hν x
    (.of_continuous (continuous_factor _ _)) (.of_continuous hh.1)
  simp only [factor_translate hν] at hj
  erw [← hj] at he
  rw [prediction_wall hf.measurable]
  exact hi.trans_le he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
