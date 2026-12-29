module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Exit
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The complete exit vector is sampled on all blocks before any rejection. Joint tails use only independence on different blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory

open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site} {i : ℕ}

abbrev Stops (U : Finset Site) := ↥(t.B U) → t.StopIndex

def exits (U : Finset Site) : Measure (t.Stops U) :=
  Measure.pi fun _ => t.firstExit.toMeasure

instance exits_probability (U : Finset Site) : IsProbabilityMeasure (t.exits U) := by
  unfold exits
  infer_instance

def alive (i : ℕ) (z : t.Stops U) := univ.filter fun b => i ≤ (z b).val

theorem mem_alive (b : ↥(t.B U)) (z : t.Stops U) :
    b ∈ t.alive i z ↔ i ≤ (z b).val := by simp [alive]

theorem alive_mono (z : t.Stops U) : Antitone fun i => t.alive i z :=
  fun _ _ hij _ hb => (t.mem_alive ..).mpr (hij.trans ((t.mem_alive ..).mp hb))

theorem alive_zero (z : t.Stops U) : t.alive 0 z = univ := by
  ext b
  simp [t.mem_alive]

variable {j : ℕ}

theorem joint_survival (S : Finset ↥(t.B U)) (n : ↥(t.B U) → ℕ)
    (hn : ∀ b ∈ S, n b ≤ t.f) :
    (t.exits U).real {z | ∀ b ∈ S, n b ≤ (z b).val} = ∏ b ∈ S, t.survival (n b) := by
  let F (b : ↥(t.B U)) := {i : t.StopIndex | n b ≤ i.val}
  change (t.exits U).real ((S : Set ↥(t.B U)).pi F) = _
  rw [Measure.real,exits,Measure.pi_pi_finset,ENNReal.toReal_prod]
  exact prod_congr rfl fun b hb => t.firstExit_tail (hn b hb)

theorem alive_probability (hi : i ≤ t.f) (b : ↥(t.B U)) :
    (t.exits U).real {z | b ∈ t.alive i z} = t.survival i := by
  simpa [t.mem_alive] using t.joint_survival {b} (fun _ => i) (fun _ _ => hi)

theorem pair_probability (hi : i ≤ t.f) (hj : j ≤ t.f) {a b : ↥(t.B U)} (hne : a ≠ b) :
    (t.exits U).real {z | a ∈ t.alive i z ∧ b ∈ t.alive j z} = t.survival i * t.survival j := by
  have ht := t.joint_survival {a,b} (fun x => if x = a then i else j)
    (fun x _ => by split <;> assumption)
  simpa [t.mem_alive,hne,hne.symm] using ht

theorem alive_mean (hi : i ≤ t.f) (U : Finset Site) :
    (∫ z, ((t.alive i z).card:ℝ) ∂t.exits U) = (t.B U).card * t.survival i := by
  let F (b : ↥(t.B U)) := {z : t.Stops U | b ∈ t.alive i z}
  have he : (fun z : t.Stops U => ((t.alive i z).card:ℝ)) =
      fun z => ∑ b, (F b).indicator 1 z := by
    funext z
    simp only [F,Set.indicator,Set.mem_ofPred_eq,t.mem_alive,Pi.one_apply,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have h (b : ↥(t.B U)) :
      (∫ z, (F b).indicator 1 z ∂t.exits U) = t.survival i :=
    (integral_indicator_one (Set.to_countable (F b)).measurableSet).trans (t.alive_probability hi b)
  simp only [h,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

/-- Joint survival of a family of different centers at their own levels. -/
theorem family_survival {κ : Type} [Fintype κ] {g : κ → ↥(t.B U)} (hg : Function.Injective g)
    {n : κ → ℕ} (hn : ∀ i, n i ≤ t.f) :
    (t.exits U).real {z | ∀ i, g i ∈ t.alive (n i) z} = ∏ i, t.survival (n i) := by
  classical
  have h := t.joint_survival (univ.image g) (Function.extend g n 0) (fun b hb => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    rw [hg.extend_apply]
    exact hn i)
  rw [prod_image hg.injOn] at h
  simp only [hg.extend_apply,forall_mem_image,mem_univ,true_imp_iff] at h
  simpa only [t.mem_alive] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
