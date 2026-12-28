module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Double

/-!
# One spin and its first difference as fading blocks

A spin fades with its own power above the resolution. Its difference by a
displacement gains one more power, from a multiple of the displacement
on. Both are uniform in the point.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection renaming turn → recolor
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh)
open Lattice.Bound (Base)
open Functional (Word)
open Scaling.Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a b : ℕ}
  {η θ D : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- The profile of one spin along the full sequence of resolutions. -/
def SpinProfile (z : Spacing → Spacing) (θ D : ℝ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ i : Fin 2, ∃ w, Profile (7 / 8) θ D r (slot z r (.inl i)) w

theorem spin_fades (hr : Tendsto r atTop atTop) (hD : SpinProfile z θ D) (i : Fin 2) :
    Fades r θ D 1 fun j => slot z (r j) (.inl i) := by
  filter_upwards [hr.eventually hD, hr.eventually_ge_atTop 16] with j hj hj₁₆
  obtain ⟨w, hw⟩ := hj i
  refine ⟨slot_bounded z (r j) _, fun n hn => ?_⟩
  rw [one_mul, Nat.cast_le] at hn
  exact ⟨(slot_support z (r j) _).mono (Finset.coe_subset.mpr (Cut.box_subset (by omega))),
    (hw.bound n (by omega)).trans (hw.above n hn)⟩

/-- One difference of a spin by at most three times a real length per resolution. -/
theorem step_fades (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (hr : Tendsto r atTop atTop) (hD₀ : 0 < D) (hD : SpinProfile z θ D) :
    ∃ C c : ℝ, 0 < C ∧ 1 ≤ c ∧ ∀ (i : Fin 2) (H : ℝ) (u : ℕ → Site), 1 ≤ H →
      (∀ᶠ j in atTop, ‖u j‖ ≤ 3 * H * r j) →
        Fades r (1 + θ) (C * H) (c * H) fun j => step (u j) (slot z (r j) (.inl i)) := by
  obtain ⟨C, hC, c, hc, hs⟩ := step_prediction hν ht 1 (by norm_num : (0 : ℝ) ≤ 7 / 8)
  have hc₁ : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine ⟨C * 20 * D, 20 * c, by positivity, by linarith only [hc₁], fun i H u hH hu => ?_⟩
  filter_upwards [hr.eventually hD, hr.eventually_ge_atTop 16, hu] with j hj hj₁₆ huj
  obtain ⟨w, hw⟩ := hj i
  have hr₁ : (1 : ℝ) ≤ r j := by exact_mod_cast (by omega : 1 ≤ r j)
  have hr₀ : (0 : ℝ) < r j := by linarith only [hr₁]
  have hHr : 1 ≤ H * r j := by nlinarith only [hH, hr₁]
  let l : ℕ := ⌈3 * H * r j⌉₊
  have hl : (l : ℝ) ≤ 4 * (H * r j) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * H * r j)).le
    change (l : ℝ) ≤ _ at this
    linarith only [this, hHr]
  have hul : u j ∈ box l := box_real.mpr (huj.trans (Nat.le_ceil _))
  have hbs := slot_bounded z (r j) (.inl i)
  have hsup := slot_support z (r j) (.inl i)
  have hmax : ((max 16 l : ℕ) : ℝ) ≤ 20 * (H * r j) := by
    rw [Nat.cast_max]
    refine max_le ?_ (by linarith only [hl, hHr])
    push_cast
    linarith only [hHr]
  have hb : IsBoundedObservable (step (u j) (slot z (r j) (.inl i))) := by
    have h₁ : IsBoundedObservable (shift (u j) (slot z (r j) (.inl i))) := hbs.translate _
    exact h₁.sub hbs
  refine ⟨hb, fun n hn => ?_⟩
  have hn₁ : (c : ℝ) * ((max 16 l : ℕ) : ℝ) ≤ n := by
    refine le_trans ?_ hn
    calc
      _ ≤ (c : ℝ) * (20 * (H * r j)) := mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = _ := by ring
  have hn₂ : c * max 16 l ≤ n := by exact_mod_cast hn₁
  have hn₃ : max 16 l ≤ n := (Nat.le_mul_of_pos_left _ (by omega)).trans hn₂
  have hrn : r j ≤ n := by
    have : (r j : ℝ) ≤ n := by
      refine le_trans ?_ hn
      nlinarith only [hc₁, hHr, hH, hr₀, mul_le_mul_of_nonneg_right hH hr₀.le]
    exact_mod_cast this
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  constructor
  · have h₁ := ((⟨hbs, hsup⟩ : Local 2 _).translate hul).depends
    have h₂ : 2 + l ≤ n := by
      have : ((2 + l : ℕ) : ℝ) ≤ n := by
        refine le_trans ?_ hn
        push_cast
        nlinarith only [hl, hHr, hc₁]
      exact_mod_cast this
    exact fun σ τ e => congrArg₂ (· - ·) (dependsOn_box_mono h₂ h₁ e)
      (dependsOn_box_mono (by omega : 2 ≤ n) hsup e)
  · have h₁ := hs (slot z (r j) (.inl i)) 16 l (u j) w hbs
      (hsup.mono (Finset.coe_subset.mpr (Cut.box_subset (by norm_num)))) (by norm_num) hul
      hw.rises hw.nonneg hw.bound n hn₂
    rw [Function.iterate_one, pow_one] at h₁
    refine h₁.trans ?_
    have h₂ := hw.above n hrn
    have h₃ : ((max 16 l : ℕ) : ℝ) / n ≤ 20 * H * ((r j : ℝ) / n) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right (hmax.trans_eq ?_) hn₀.le
      ring
    calc
      _ ≤ C * (20 * H * ((r j : ℝ) / n)) * (D * ((r j : ℝ) / n) ^ θ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₃ hC.le) h₂ (hw.nonneg n (by omega))
          (by positivity)
      _ = _ := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
        ring

theorem placed_step (r : ℕ → ℕ) (p q : Point 2) (X : ℕ → Observable)
    (j : ℕ) : placed r p (fun j => step (cell (mesh (r j)) q - cell (mesh (r j)) p) (X j)) j =
      placed r q X j - placed r p X j := by
  unfold placed
  rw [step_shift, add_sub_cancel]

theorem functional_add (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a b : ℕ) (r h : ℕ → ℕ) (v w : Word) : functional ν z a b r h (v + w) =
      value ν a b r h fun j => reading z (r j) v * reading z (r j) w := by
  unfold functional reading
  simp only [Multiset.map_add, Multiset.prod_add]

theorem reading_spin (z : Spacing → Spacing) (r : ℕ → ℕ) (i : Fin 2) (p : Point 2) (j : ℕ) :
    reading z (r j) (Functional.spinAt i p) = placed r p (fun j => slot z (r j) (.inl i)) j := by
  unfold reading Functional.spinAt
  rw [Multiset.map_singleton, Multiset.prod_singleton]
  rfl

theorem reading_bond (z : Spacing → Spacing) (r : ℕ → ℕ) (i : Fin 3) (p : Point 2) (j : ℕ) :
    reading z (r j) (Functional.bondAt i p) = placed r p (fun j => slot z (r j) (.inr i)) j := by
  unfold reading Functional.bondAt
  rw [Multiset.map_singleton, Multiset.prod_singleton]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
