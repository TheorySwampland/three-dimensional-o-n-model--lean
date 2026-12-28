module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Band

/-! Sequential inspection of separated annuli. The measure may be
unnormalized and the exchange of the two colours may have a small error.
Only two-event mixing between the past and the next annulus is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Stress.Fixed.Gap

structure Inspection where
  t : ℕ → ℕ
  L : ℕ → ℕ

namespace Inspection

open Delete.Bond (Local)

variable (r : Inspection) {μ : Measure Sample} {i : Fin 2} {m : ℕ} {ε : ℝ}

def event (j : ℕ) (i : Fin 2) := three (r.t j) (r.L j) i

def past (i : Fin 2) : ℕ → Set Sample
  | 0 => Set.univ
  | j + 1 => past i j ∩ r.event j i

theorem mem_past {ω : Sample} :
    ω ∈ r.past i m ↔ ∀ j < m, ω ∈ r.event j i := by
  induction m with
  | zero => simp [past]
  | succ m ih => simp only [past, Set.mem_inter_iff, ih, Nat.forall_lt_succ_right]

theorem local_past {S : Set Site} (h : ∀ j < m, (Arm.window (r.t j) (r.L j) : Set Site) ⊆ S) :
    Local S (r.past i m) := by
  induction m with
  | zero => exact ⟨MeasurableSet.univ, fun _ _ _ _ => Iff.rfl⟩
  | succ m ih =>
    exact (ih fun j hj => h j (by omega)).inter
      ((local_three _ _ _).mono (h m (by omega)))

def Both (μ : Measure Sample) (j : ℕ) : Prop :=
  μ.real (r.event j 0 ∩ r.event j 1) ≤ 1 / 4

def Exchange (μ : Measure Sample) (j : ℕ) : Prop :=
  |μ.real (r.event j 0) - μ.real (r.event j 1)| ≤ 1 / 8

def Mix (μ : Measure Sample) (ε : ℝ) (j : ℕ) (i : Fin 2) : Prop :=
  μ.real (r.past i j ∩ r.event j i) ≤ μ.real (r.past i j) * μ.real (r.event j i) + ε

variable [IsFiniteMeasure μ]

theorem single (hm : μ.real Set.univ ≤ 9 / 8) {j : ℕ} (hb : r.Both μ j)
    (he : r.Exchange μ j) (i : Fin 2) : μ.real (r.event j i) ≤ 3 / 4 := by
  have hu : μ.real (r.event j 0 ∪ r.event j 1) ≤ 9 / 8 :=
    (measureReal_mono (Set.subset_univ _)).trans hm
  have h := measureReal_union_add_inter (μ := μ) (s := r.event j 0)
    (t := r.event j 1) (local_three _ _ _).measurable
  have he' := abs_le.mp he
  unfold Both at hb
  fin_cases i
  · change μ.real (r.event j 0) ≤ 3 / 4
    linarith only [hu, h, he'.2, hb]
  · change μ.real (r.event j 1) ≤ 3 / 4
    linarith only [hu, h, he'.1, hb]

theorem decay (hm : μ.real Set.univ ≤ 9 / 8) (hε : 0 ≤ ε)
    (hb : ∀ j < m, r.Both μ j)
    (he : ∀ j < m, r.Exchange μ j)
    (hx : ∀ j < m, r.Mix μ ε j i) :
    μ.real (r.past i m) ≤ 2 * (3 / 4 : ℝ) ^ m + 4 * ε := by
  induction m with
  | zero =>
    rw [past, pow_zero]
    linarith
  | succ m ih =>
    have h₁ := ih (fun j hj => hb j (by omega)) (fun j hj => he j (by omega))
      (fun j hj => hx j (by omega))
    have h₂ := r.single hm (hb m (by omega)) (he m (by omega)) i
    have h₃ := mul_le_mul_of_nonneg_left h₂
      (measureReal_nonneg (μ := μ) (s := r.past i m))
    refine (hx m (by omega)).trans ?_
    rw [pow_succ]
    linarith only [h₁, h₃]

end Inspection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
