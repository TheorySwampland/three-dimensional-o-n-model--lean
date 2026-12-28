module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Angular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-! The zero set of the straight-arm deficit is unchanged by truncating
positive secants at one. This permits infinite slopes at exceptional
fields and still gives a real lower semicontinuous test on each end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Set

/-- Fixed-arm observations along the heated orbit. The order is
needed only on the original orbit. -/
structure Observation (P : FieldLaw 2) (G : ℝ → ℝ) (f : ℕ → FieldLaw 2 → ℝ) : Prop where
  order : ∀ t, Monotone (fun n => f n (flow P G t))
  time : ∀ n, Continuous (fun t => f n (flow P G t))
  limit : ∀ (s : ℕ → ℝ) (Q : FieldLaw 2), Tendsto (fun i => |s i|) atTop atTop →
    HasFieldLimit atTop (flow P G ∘ s) Q → ∀ n,
      Continuous (fun t => f n (flow Q (profile Q) t)) ∧
      Tendsto (fun i => f n (flow P G (s i))) atTop (𝓝 (f n Q))

def clip (x : ℝ) : ℝ := min 1 (max 0 x)

def deficit (f : ℕ → FieldLaw 2 → ℝ) (Y : FieldLaw 2) : ℝ :=
  ⨆ n, clip (f n Y)

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {f : ℕ → FieldLaw 2 → ℝ}

theorem clip_bounds (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem continuous_clip : Continuous clip :=
  continuous_const.min (continuous_const.max continuous_id)

theorem clip_bdd (f : ℕ → FieldLaw 2 → ℝ) (Y : FieldLaw 2) :
    BddAbove (range fun n => clip (f n Y)) :=
  ⟨1, forall_mem_range.mpr fun _ => (clip_bounds _).2⟩

theorem clip_le (f : ℕ → FieldLaw 2 → ℝ) (Y : FieldLaw 2) (n : ℕ) :
    clip (f n Y) ≤ deficit f Y := le_ciSup (clip_bdd f Y) n

theorem deficit_bounds (f : ℕ → FieldLaw 2 → ℝ) (Y : FieldLaw 2) :
    deficit f Y ∈ Icc 0 1 :=
  ⟨(clip_bounds _).1.trans (clip_le f Y 0), ciSup_le fun _ => (clip_bounds _).2⟩

theorem deficit_eq_zero : deficit f Q = 0 ↔ ∀ n, f n Q ≤ 0 := by
  constructor
  · intro h n
    by_contra! hp
    have h₁ : 0 < clip (f n Q) := lt_min zero_lt_one (lt_max_of_lt_right hp)
    exact h₁.not_ge ((clip_le f Q n).trans_eq h)
  · intro h
    exact le_antisymm (ciSup_le fun n => (min_le_right _ _).trans (max_le le_rfl (h n)))
      (deficit_bounds _ _).1

theorem lower_deficit {Y : ℝ → FieldLaw 2} (hc : ∀ n, Continuous (fun t => f n (Y t))) :
    LowerSemicontinuous (fun t => deficit f (Y t)) :=
  lowerSemicontinuous_ciSup (f := fun n t => clip (f n (Y t)))
    (fun t => clip_bdd f (Y t)) fun n => (continuous_clip.comp (hc n)).lowerSemicontinuous

theorem Observation.limit_clip (h : Observation P G f) (t : ℝ) :
    Tendsto (fun n => clip (f n (flow P G t))) atTop (𝓝 (deficit f (flow P G t))) :=
  tendsto_atTop_ciSup
    (fun _ _ hle => min_le_min le_rfl (max_le_max le_rfl (h.order t hle)))
    (clip_bdd f _)

theorem Observation.integral_clip (h : Observation P G f) (a b : ℝ) :
    Tendsto (fun n => ∫ t in a..b, clip (f n (flow P G t))) atTop
      (𝓝 (∫ t in a..b, deficit f (flow P G t))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (1 : ℝ)) (Eventually.of_forall fun n =>
      (continuous_clip.comp (h.time n)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ _ => ?_) intervalIntegrable_const
    (ae_of_all _ fun t _ => h.limit_clip t)
  rw [Real.norm_eq_abs, abs_of_nonneg (clip_bounds _).1]
  exact (clip_bounds _).2

theorem Observation.angular (h : Observation P G f) {B : ℝ}
    (hi : ∀ a b : ℝ, a ≤ b → (∫ t in a..b, deficit f (flow P G t)) ≤ B) :
    Angular P G (deficit f) := by
  refine ⟨fun _ => (deficit_bounds _ _).1, ⟨B, fun a b hab => ⟨?_, hi a b hab⟩⟩, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.of_bound (lower_deficit h.time).measurable.aestronglyMeasurable
      1 (ae_of_all _ fun _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (deficit_bounds _ _).1]
    exact (deficit_bounds _ _).2
  · intro s Q hs hl
    have hh := h.limit s Q hs hl
    refine ⟨(deficit_bounds _ _).1, lower_deficit fun n => (hh n).1, fun c hc => ?_⟩
    obtain ⟨n, hn⟩ := (lt_ciSup_iff (clip_bdd f Q)).mp hc
    have ht := (continuous_clip.tendsto _).comp (hh n).2
    exact (ht.eventually_const_lt hn).mono fun _ he => he.trans_le (clip_le _ _ n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
