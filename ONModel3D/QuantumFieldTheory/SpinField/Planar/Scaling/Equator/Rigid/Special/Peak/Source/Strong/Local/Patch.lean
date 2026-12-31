module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Local.Window
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A lattice window of physical radius R meets only O(R³) unit
patches. Partition its signal using Euclidean division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Local

open NonGaussian Filter MeasureTheory Real Set StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)

def index (s : ℕ) (y : Site) : Site := fun i => y i / (s : ℤ)

def center (s : ℕ) (x : Site) : Site := fun i => x i * (s : ℤ)

def patch (s : ℕ) (b : Site → ℝ) (x y : Site) := if index s y = x then b y else 0

variable {s n : ℕ} {b : Site → ℝ} {R : ℝ} {F : Frame} {g : Point 2 → ℝ}

theorem near (hs : 0 < s) (y : Site) : y ∈ move (center s (index s y)) (box s) := by
  let x := center s (index s y)
  have hp : (0:ℤ) < s := by exact_mod_cast hs
  have hi : y - x ∈ box s := by
    rw [box_mem_iff]
    intro i
    change -(s:ℤ) ≤ y i - y i / (s:ℤ) * s ∧ y i - y i / (s:ℤ) * s ≤ s
    rw [mul_comm (y i / (s:ℤ)),← Int.emod_def]
    exact ⟨(neg_nonpos.mpr hp.le).trans (Int.emod_nonneg _ hp.ne'),
      (Int.emod_lt_of_pos _ hp).le⟩
  simpa only [show x + (y - x) = y by abel] using (mem_move x (y - x)).mpr hi

theorem inside (hs : 0 < s) {y : Site} (hy : y ∈ box (n*s)) :
    index s y ∈ box n := by
  rw [box_mem_iff] at hy ⊢
  intro i
  specialize hy i
  rw [Nat.cast_mul] at hy
  have hp : (0:ℤ) < s := by exact_mod_cast hs
  exact ⟨(Int.le_ediv_iff_mul_le hp).mpr (by rw [neg_mul]; exact hy.1),
    Int.ediv_le_of_le_mul hp hy.2⟩

theorem split (hs : 0 < s) (hb : ∀ y ∉ box (n*s), b y = 0)
    (D : Finset Site) (σ : SpinConfiguration 2) :
    ∑ x ∈ box n, Price.probe D (patch s b x) σ = Price.probe D b σ := by
  unfold Price.probe
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ box (n*s)
  · rw [← Finset.sum_mul]
    simp [patch,inside hs hy]
  simp [patch,hb y hy]

theorem price {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C : ℝ}
    (h : Uniform ν B C) (hs : 0 < s) {a : Site → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ y, a y ≤ B / Report.unit ν s) (h₂ : ∀ y, b y ≤ B / Report.unit ν s)
    (D : Finset Site) (x : Site) :
    Price.mean D a (Price.envelope 1 (Price.probe D (patch s b x))) ≤ C := by
  refine h hs (center s x) D ha (fun y => ?_) h₁ (fun y => ?_) (fun y hy => ?_)
  · exact ite_nonneg (hb y) le_rfl
  · unfold patch
    split_ifs
    · exact h₂ y
    exact (hb y).trans (h₂ y)
  exact ite_eq_right fun he => hy (by rw [← he]; exact near hs y)

theorem cover (hR : 1 ≤ R) (ht : 0 ≤ F.t) (hρ : F.ρ ≤ 1)
    (hg : ∀ x, ‖x‖ > R → g x = 0) :
    F.CoversField g (box (⌈3*R⌉₊ * ⌈exp F.t⌉₊)) := by
  intro x hx
  apply Frame.covers_box
  rw [Nat.cast_mul]
  have he : exp (-F.t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hy : ‖x‖ ≤ R := le_of_not_gt fun hh => hx (hg x hh)
  exact mul_le_mul (le_trans (by linarith : ‖x‖ + F.ρ + exp (-F.t) ≤ 3*R)
    (Nat.le_ceil _)) (Nat.le_ceil _) (exp_pos _).le (Nat.cast_nonneg _)

theorem count (hR : 1 ≤ R) :
    0 < ((box ⌈3*R⌉₊).card : ℝ) ∧ ((box ⌈3*R⌉₊).card : ℝ) ≤ 729 * R^3 := by
  rw [box_card]
  push_cast
  have he := Nat.ceil_lt_add_one (show 0 ≤ 3*R by linarith)
  refine ⟨by positivity,le_trans (b := (9*R)^3) ?_ ?_⟩
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Local
end
