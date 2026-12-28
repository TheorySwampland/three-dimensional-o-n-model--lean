module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moves

/-!
# The functional is equicontinuous in the sites

At one index of the sequence the normalized pairing changes by at most a
constant times the displacement of the sites, in units of the resolution.
The bound is uniform over all separated positions of the letters.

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
open Displacement.Report.Projection (turn)
open scoped Topology

open Gap.Compact (ApartAt)
open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η ρ δ : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- Letters at moving sites. -/
def letters (z : Spacing → Spacing) (r : ℕ) (l : Fin m → Base) (y : Fin m → Site) : Observable :=
  boxWord y fun i => slot z r (l i)

theorem letters_apply (z : Spacing → Spacing) (r : ℕ) (l : Fin m → Base) (y : Fin m → Site) :
    letters z r l y = ∏ i, shift (y i) (slot z r (l i)) := by
  funext σ
  rw [Finset.prod_apply]
  rfl

theorem letters_bounded (z : Spacing → Spacing) (r : ℕ) (l : Fin m → Base) (y : Fin m → Site) :
    IsBoundedObservable (letters z r l y) :=
  Transfer.group_bounded (fun i => slot_bounded z r (l i)) y Finset.univ

/-- One letter and one difference, below the resolution. -/
theorem letter_bounds (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) : ∃ D : ℝ, 0 < D ∧ ∃ c : ℕ, 2 ≤ c ∧ ∀ᶠ r : ℕ in atTop, ∀ b : Base,
      (∀ q : ℕ, 16 ≤ q → q ≤ r → prediction (slot z r b) q ≤ D * ((r : ℝ) / q) ^ 2) ∧
      ∀ (L : ℕ) (u : Site), u ∈ box L → ∀ q : ℕ, c * max 16 L ≤ q → q ≤ r →
        prediction (step u (slot z r b)) q ≤
          D * (((max 16 L : ℕ) : ℝ) / q) * ((r : ℝ) / q) ^ 2 := by
  obtain ⟨θ, D₁, _, _, hD₁, h₁⟩ := spin_profile hν hS hl ht
  obtain ⟨D₂, hD₂, h₂⟩ := bond_profile ht hp
  obtain ⟨C₁, hC₁, c₁, _, hs₁⟩ := step_prediction hν ht 1 (by norm_num : (0 : ℝ) ≤ 7 / 8)
  obtain ⟨C₂, hC₂, c₂, _, hs₂⟩ := step_prediction hν ht 1 (by norm_num : (0 : ℝ) ≤ 2)
  let D := max (max D₁ D₂) (max (C₁ * D₁) (C₂ * D₂))
  have hD : 0 < D := lt_max_of_lt_left (lt_max_of_lt_left hD₁)
  refine ⟨D, hD, max (max c₁ c₂) 2, le_max_right _ _, ?_⟩
  filter_upwards [h₁, eventually_gt_atTop 0] with r hr hr₀ b
  have hsup {κ p E G : ℝ} {c : ℕ} {w : ℕ → ℝ} (hE : 0 < E) (hG : 0 < G) (hκ : κ ≤ 2)
      (hED : E ≤ D) (hGD : G * E ≤ D) (hw : Profile κ p E r (slot z r b) w)
      (hs : ∀ (X : Observable) (e l : ℕ) (u : Site) (w : ℕ → ℝ), IsBoundedObservable X →
        DependsOn X (box e : Set Site) → 1 ≤ e → u ∈ box l → Rises κ e w →
          (∀ n, e ≤ n → 0 ≤ w n) → (∀ n, e ≤ n → prediction X n ≤ w n) → ∀ n : ℕ,
            c * max e l ≤ n → prediction ((step u)^[1] X) n ≤
              G * (((max e l : ℕ) : ℝ) / n) ^ 1 * w n) :
      (∀ q : ℕ, 16 ≤ q → q ≤ r → prediction (slot z r b) q ≤ D * ((r : ℝ) / q) ^ 2) ∧
      ∀ (L : ℕ) (u : Site), u ∈ box L → ∀ q : ℕ, c * max 16 L ≤ q → 16 ≤ q → q ≤ r →
        prediction (step u (slot z r b)) q ≤
          D * (((max 16 L : ℕ) : ℝ) / q) * ((r : ℝ) / q) ^ 2 := by
    have hwq (q : ℕ) (h₁₆ : 16 ≤ q) (hq : q ≤ r) : w q ≤ E * ((r : ℝ) / q) ^ 2 := by
      have hq₀ : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      refine (hw.below q (by omega) hq).trans (mul_le_mul_of_nonneg_left ?_ hE.le)
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hq₀).mpr (by exact_mod_cast hq)) hκ
    refine ⟨fun q h₁₆ hq => (hw.bound q h₁₆).trans ((hwq q h₁₆ hq).trans
      (mul_le_mul_of_nonneg_right hED (by positivity))), fun L u hu q hcq h₁₆ hq => ?_⟩
    have h := hs (slot z r b) 16 L u w (slot_bounded z r b)
      ((slot_support z r b).mono (Finset.coe_subset.mpr (Cut.box_subset (by norm_num))))
      (by norm_num) hu hw.rises hw.nonneg hw.bound q hcq
    rw [Function.iterate_one, pow_one] at h
    refine h.trans ?_
    calc
      _ ≤ G * (((max 16 L : ℕ) : ℝ) / q) * (E * ((r : ℝ) / q) ^ 2) :=
        mul_le_mul_of_nonneg_left (hwq q h₁₆ hq) (by positivity)
      _ = G * E * (((max 16 L : ℕ) : ℝ) / q) * ((r : ℝ) / q) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hfin {c : ℕ} (hc : c ≤ max (max c₁ c₂) 2)
      (hh : (∀ q : ℕ, 16 ≤ q → q ≤ r → prediction (slot z r b) q ≤ D * ((r : ℝ) / q) ^ 2) ∧
        ∀ (L : ℕ) (u : Site), u ∈ box L → ∀ q : ℕ, c * max 16 L ≤ q → 16 ≤ q → q ≤ r →
          prediction (step u (slot z r b)) q ≤
            D * (((max 16 L : ℕ) : ℝ) / q) * ((r : ℝ) / q) ^ 2) :
      (∀ q : ℕ, 16 ≤ q → q ≤ r → prediction (slot z r b) q ≤ D * ((r : ℝ) / q) ^ 2) ∧
      ∀ (L : ℕ) (u : Site), u ∈ box L → ∀ q : ℕ, max (max c₁ c₂) 2 * max 16 L ≤ q → q ≤ r →
        prediction (step u (slot z r b)) q ≤
          D * (((max 16 L : ℕ) : ℝ) / q) * ((r : ℝ) / q) ^ 2 := by
    refine ⟨hh.1, fun L u hu q hq hqr => hh.2 L u hu q ((Nat.mul_le_mul_right _ hc).trans hq) ?_ hqr⟩
    have h₁ := Nat.mul_le_mul (le_max_right (max c₁ c₂) 2) (le_max_left 16 L)
    omega
  cases b with
  | inl i =>
    obtain ⟨w, hw⟩ := hr i
    exact hfin ((le_max_left _ _).trans (le_max_left _ _))
      (hsup hD₁ hC₁ (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)) hw hs₁)
  | inr i =>
    obtain ⟨w, hw⟩ := h₂ z r hr₀ i
    exact hfin ((le_max_right _ _).trans (le_max_left _ _))
      (hsup hD₂ hC₂ le_rfl ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) hw hs₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
