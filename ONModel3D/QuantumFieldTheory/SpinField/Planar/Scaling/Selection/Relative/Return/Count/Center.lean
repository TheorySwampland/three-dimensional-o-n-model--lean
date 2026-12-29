module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Pair

/-! Events of an ordinary bridge on the chosen layer and the formula
for summing such events over a finite family of centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary ordinary_total response tested)
open Equator.Arm.Opening.Guard
open scoped Classical ENNReal

variable {Λ : Finset Site} {z : ℤ} {t R : ℕ} {c : Site} {s : Finset ↥Λ}
local notation "G" => freeGraph betaChi_pos.le Λ

def tight (z : ℤ) (t : ℕ) : Set (Finset ↥Λ) :=
  {s | ∀ i ∈ s, ∀ j ∈ s, i.val 0 = z → j.val 0 = z → i.val - j.val ∈ box t}

def confined (z : ℤ) (c : Site) (R : ℕ) : Set (Finset ↥Λ) :=
  {s | ∀ i ∈ s, i.val 0 = z → i.val - c ∈ box R}

def touch (c : Site) (l : ℕ) : Set (Finset ↥Λ) :=
  {s | ∃ i ∈ s, i.val - c ∈ box l}

def inBox (N : ℕ) : Set (Finset ↥Λ) := {s | ∀ i ∈ s, i.val ∈ box N}

theorem mass_tight (a b : ↥Λ) (z : ℤ) (t : ℕ) : mass z t a b = sample 1 a b (tight z t) :=
  mass_eq z t a b

theorem tight_mono (h : t ≤ R) : (tight z t : Set (Finset ↥Λ)) ⊆ tight z R :=
  fun _ hs i hi j hj hiz hjz => Hole.box_grow h (hs i hi j hj hiz hjz)

theorem confined_tight (hs : s ∈ confined z c R) : s ∈ tight z (2 * R) := by
  intro i hi j hj hiz hjz
  simpa only [sub_sub_sub_cancel_right, two_mul] using Hole.box_sub (hs i hi hiz) (hs j hj hjz)

theorem sum_sample {I : Type*} (C : Finset I) (a b : ↥Λ) (E : I → Set (Finset ↥Λ)) :
    (∑ c ∈ C, sample 1 a b (E c)) = ∑' w : List ↥Λ,
      (C.filter fun c => w.toFinset ∈ E c).card * ordinary G 1 a b w := by
  simp only [sample, tested, ite_mul, one_mul, zero_mul]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun w => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem sample_mono (a b : ↥Λ) {P Q : Set (Finset ↥Λ)} (h : P ⊆ Q) : sample 1 a b P ≤ sample 1 a b Q := by
  simp only [sample, tested, ite_mul, one_mul, zero_mul]
  refine tsum_le_tsum fun w => ?_
  by_cases hw : w.toFinset ∈ P
  · rw [ite_eq_left hw, ite_eq_left (h hw)]
  · rw [ite_eq_right hw]
    exact zero_le

theorem sample_ne_top (a b : ↥Λ) (P : Set (Finset ↥Λ)) : sample 1 a b P ≠ ⊤ := by
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := response G 1 a b))
  rw [← ordinary_total G zero_le_one]
  simp only [sample, tested, ite_mul, one_mul, zero_mul]
  refine tsum_le_tsum fun w => ?_
  split <;> simp

theorem sample_sdiff (a b : ↥Λ) {P Q : Set (Finset ↥Λ)} (h : P ⊆ Q) :
    sample 1 a b (Q \ P) = sample 1 a b Q - sample 1 a b P := by
  apply (ENNReal.add_right_inj (sample_ne_top a b P)).mp
  rw [add_comm (sample 1 a b P) (_ - _), tsub_add_cancel_of_le (sample_mono a b h)]
  simp only [sample, tested, ite_mul, one_mul, zero_mul, ← tsum_add]
  refine tsum_congr fun w => ?_
  by_cases hp : w.toFinset ∈ P
  · simp [hp, h hp]
  · by_cases hq : w.toFinset ∈ Q <;> simp [hp, hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
