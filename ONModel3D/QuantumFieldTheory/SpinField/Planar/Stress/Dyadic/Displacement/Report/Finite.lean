module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd

/-!
# Absorbing the error of a finite collection of magnetic tests

A wall prediction can be approximated in a larger cube. The local
sixth-moment induction is applied there, strictly before estimating
the original reading at the same mirror.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

/-- The first argument is fixed before choosing a lattice scale.
The second one is the radius in lattice steps. -/
abbrev Family := ℕ → ℕ → Set Observable

/-- Approximate the conditional prediction on the wall of radius 2r
by tests supported in the cube of radius 3r. -/
def Approximation (P : Parity) (F : Family) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ᶠ r : ℕ in atTop, ∀ X : Observable,
    Test r X P → (∀ σ, |X σ| ≤ 1) →
      ∃ Y ∈ F n r, Test (3*r) Y P ∧ moment (3*r) (wall (2*r) X - Y) ≤ δ^6

/-- Estimate for the selected finite family. The hypothesis `Earlier`
permits use of the induction estimate on strictly smaller differences
between the mirror and support radii. -/
def Detection (ν : ProbabilityMeasure (SpinConfiguration 2)) (q : ℝ)
    (P : Parity) (F : Family) : Prop :=
  ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ U : ℝ, ∀ᶠ r : ℕ in atTop,
    ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, U ≤ A →
    Earlier ν A q r r s P → ∀ Y ∈ F n r, Test (3*r) Y P →
      mirror ν Y s ≤ bound A q r s η

variable {P : Parity} {A q K M η : ℝ}

theorem unit_test (hX : Test r X P) (a : ℝ) : Test r (a • X) P := by
  refine ⟨hX.bounded.smul a, fun _ _ hh => congrArg (a * ·) (hX.support hh), ?_, ?_⟩
  · intro O hO σ τ hστ
    exact congrArg (a * ·) (hX.invariant O hO σ τ hστ)
  · intro σ
    simp only [Pi.smul_apply, smul_eq_mul, hX.odd, mul_neg]

theorem unit_sup (h : ∀ X : Observable, Test r X P → (∀ σ, |X σ| ≤ 1) →
      mirror ν X s ≤ bound K q r s 1) : SupBound ν K q r s P := by
  intro X hX M hM hB
  have hx (σ) : |(M⁻¹ • X) σ| ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM),
      inv_mul_le_iff₀ hM, mul_one]
    exact hB σ
  have hu := h _ (unit_test hX M⁻¹) hx
  rw [Shell.mirror_smul, abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM] at hu
  exact hu.trans_eq (by unfold bound; ring)

theorem wall_compare (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hs : 3*r ≤ s) (hh : Earlier ν A q r r s P)
    (hη : 0 < η) (hX : Test r X P) (hY : Test (3*r) Y P)
    (hM : moment (3*r) (wall (2*r) X - Y) ≤ (η / (3:ℝ)^q)^6)
    (hy : mirror ν Y s ≤ bound A q r s η) :
    mirror ν X s ≤ bound (2*η*A) q r s 1 := by
  have hw : Test (3*r) (wall (2*r) X) P := by
    have hv := wall_test hX (by omega : 0 < 2*r) (by omega)
    exact ⟨hv.bounded, dependsOn_box_mono (by omega) hv.support, hv.invariant, hv.odd⟩
  have he := hw.sub hY
  have h := hh (3*r) s (by omega) (by omega) hs (by omega) _ _ he (by positivity) hM
  have htri := add_le hν ((he.local ν).enlarge hs) ((hY.local ν).enlarge hs)
  rw [sub_add_cancel, mirror_wall hν hX.bounded
    (dependsOn_box_mono (r := r) (by omega : r ≤ 2*r) hX.support) (by omega)
    (by omega)] at htri
  refine htri.trans ((add_le_add h hy).trans_eq ?_)
  unfold bound
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
  have h3 : 0 < (3:ℝ)^q := by positivity
  field_simp
  ring

variable {F : Family}

theorem reduce (hν : IsFreeBoundaryState betaChi ν) (ha : Approximation P F)
    (hm : Detection ν q P F) (hη : 0 < η) :
    ∃ k : ℕ, ∃ U : ℝ, ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, U ≤ A →
      Earlier ν A q r r s P → SupBound ν (2*η*A) q r s P := by
  obtain ⟨n,hn⟩ := ha (η / (3:ℝ)^q) (by positivity)
  obtain ⟨k,U,hu⟩ := hm n η hη
  refine ⟨max k 3,U,?_⟩
  filter_upwards [hn,hu,eventually_gt_atTop 0] with r hra hru hr s hs A hA hh
  refine unit_sup ?_
  intro X hX hx
  obtain ⟨Y,hf,hy,he⟩ := hra X hX hx
  have hs' := (Nat.mul_le_mul_right r (le_max_left k 3)).trans hs
  exact wall_compare hν hr ((Nat.mul_le_mul_right r (le_max_right k 3)).trans hs)
    hh hη hX hy he (hru s hs' A hA hh Y hf hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
