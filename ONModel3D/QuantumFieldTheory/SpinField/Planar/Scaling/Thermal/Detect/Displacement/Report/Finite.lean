module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd

/-! Passing from a fixed family of magnetic observables to all bounded odd
tests. The approximation is needed only below a small part of the
correlation length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

/-- Approximate the conditional prediction on the wall of radius 2r
by tests supported in the cube of radius 3r. -/
def Approximation (P : Parity)
    (F : ProbabilityMeasure (SpinConfiguration 2) → Family) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (θ : ℝ), 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
    ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν → (r:ℝ) * m β ≤ θ →
    ∀ X : Observable,
    Test r X P → (∀ σ, |X σ| ≤ 1) →
      ∃ Y ∈ F ν n r, Test (3*r) Y P ∧ moment β (3*r) (wall β (2*r) X - Y) ≤ δ^6

/-- Estimate for the selected finite family. The hypothesis `Earlier`
permits use of the induction estimate on strictly smaller differences
between the mirror and support radii. -/
def Detection (q : ℝ) (P : Parity)
    (F : ProbabilityMeasure (SpinConfiguration 2) → Family) : Prop :=
  ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ U : ℝ, ∀ᶠ r : ℕ in atTop,
    ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, U ≤ A →
    Earlier β ν A q r r s P → ∀ Y ∈ F ν n r, Test (3*r) Y P →
      mirror ν Y s ≤ bound A q r s η

variable {P : Parity} {A q K M η : ℝ}

theorem wall_compare (hν : Row β ν)
    (hr : 0 < r) (hs : 3*r ≤ s) (hh : Earlier β ν A q r r s P)
    (hη : 0 < η) (hX : Test r X P) (hY : Test (3*r) Y P)
    (hM : moment β (3*r) (wall β (2*r) X - Y) ≤ (η / (3:ℝ)^q)^6)
    (hy : mirror ν Y s ≤ bound A q r s η) :
    mirror ν X s ≤ bound (2*η*A) q r s 1 := by
  have hw : Test (3*r) (wall β (2*r) X) P := by
    have hv := wall_test (β := β) hX (by omega : 0 < 2*r) (by omega)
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

variable {F : ProbabilityMeasure (SpinConfiguration 2) → Family}

theorem reduce (ha : Approximation P F)
    (hm : Detection q P F) (hη : 0 < η) :
    ∃ (k : ℕ) (U θ : ℝ), 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
      ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν → (r:ℝ) * m β ≤ θ →
      ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, U ≤ A →
      Earlier β ν A q r r s P → SupBound ν (2*η*A) q r s P := by
  obtain ⟨n,θ,hθ,hn⟩ := ha (η / (3:ℝ)^q) (by positivity)
  obtain ⟨k,U,hu⟩ := hm n η hη
  refine ⟨max k 3,U,θ,hθ,?_⟩
  filter_upwards [hn,hu,eventually_gt_atTop 0] with r hra hru hr β ν hν hw s hs A hA hh
  refine unit_sup ?_
  intro X hX hx
  obtain ⟨Y,hf,hy,he⟩ := hra β ν hν hw X hX hx
  have hs' := (Nat.mul_le_mul_right r (le_max_left k 3)).trans hs
  exact wall_compare hν hr ((Nat.mul_le_mul_right r (le_max_right k 3)).trans hs)
    hh hη hX hy he (hru β ν hν s hs' A hA hh Y hf hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
