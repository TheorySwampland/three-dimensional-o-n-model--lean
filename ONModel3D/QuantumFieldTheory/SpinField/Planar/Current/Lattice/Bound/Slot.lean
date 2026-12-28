module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Charts for products of bond currents and spins

A real spin component carries the magnetic unit. A bond current carries
two inverse powers of the spacing, and its prediction from a cube loses
two powers of the radius. Reflection of separated products then gives
uniform holomorphic charts for every finite word.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing} {m : ℕ}

/-- The two real spin components and the three bond directions. -/
abbrev Base : Type := Fin 2 ⊕ Fin 3

/-- The basic insertion at the origin, in physical units. -/
def base (z : Spacing → Spacing) (a : Spacing) : Base → Observable
  | .inl i => fun σ => (z a).val * (σ 0).val i
  | .inr i => (a.val⁻¹ ^ 2) • atom i

theorem base_bounded (z : Spacing → Spacing) (a : Spacing) (b : Base) :
    IsBoundedObservable (base z a b) := by
  cases b with
  | inl i => exact (coordinate_bounded 0 i).smul (z a).val
  | inr i => exact (atom_local i).bounded.smul _

theorem base_support (z : Spacing → Spacing) (a : Spacing) (b : Base) :
    DependsOn (base z a b) (box 1 : Set Site) := by
  intro σ τ h
  cases b with
  | inl i => simp only [base, h 0 (mem_box_norm.mpr (by simp))]
  | inr i => simp only [base, Pi.smul_apply, (atom_local i).depends h]

theorem base_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (ha : Vanishing a) {ρ : ℝ} {p : ℕ → ℕ} (hρ : 0 < ρ)
    (hr : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) (b : Base) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ k in atTop, prediction (base z (a k) b) (p k) ≤ E := by
  cases b with
  | inl i =>
    obtain ⟨E, hE, he⟩ := spin_of_twist hν hS h ht _ _ _ ha hρ hr
    exact ⟨E, hE, he.mono fun _ hk => hk i⟩
  | inr i =>
    obtain ⟨B, hB, hb⟩ := hp
    refine ⟨B / (ρ / 2) ^ 2, by positivity, ?_⟩
    filter_upwards [hr.eventually_const_le (half_lt_self hρ)] with k hk
    have hq : 0 < (p k : ℝ) := by
      by_contra hn
      have hz : (p k : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg _)
      rw [hz, mul_zero] at hk
      linarith only [hk, hρ]
    have ha' : 0 < (a k).val := (a k).property
    rw [base, prediction_smul, abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    calc
      _ ≤ ((a k).val⁻¹ ^ 2 * prediction (atom i) (p k)) * ((a k).val * p k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 2)
          (mul_nonneg (by positivity) (prediction_nonneg _ _))
      _ = (p k : ℝ) ^ 2 * prediction (atom i) (p k) := by
        field_simp
      _ ≤ B := hb (p k) (p k) le_rfl i

/-- The product at the lattice centers of all its insertions. -/
def baseWord (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : Spacing) (b : Fin m → Base) : (Fin m → Site) → ℝ :=
  Transfer.productWord ν fun i => base z a (b i)

/-- Every finite word has bounded holomorphic charts near separated centers. -/
theorem hasCharts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (ha : Vanishing a) (b : Fin m → Base) :
    Difference.HasCharts a (fun k => baseWord ν z (a k) b) := by
  have hB : Transfer.SquareBound ν a (fun k i => base z (a k) (b i)) := by
    refine Transfer.squareBound_of_wall hν (wall_of_twist hν ht) ha
      (fun k i => base_bounded z (a k) (b i)) ?_
      (fun hρ hr i => base_prediction hν hS h ht hp ha hρ hr (b i))
    intro ρ p hρ hr
    filter_upwards [(tendsto_radius_steps ha hρ hr).eventually_ge_atTop 1] with k hk i
    exact (base_support z (a k) (b i)).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hk))
  refine (hB.cutFamily (NonGaussian.Threshold.reflected hν).1 ha
    (fun k i => base_bounded z (a k) (b i)) (r := fun _ => 1) ?_
    (fun k i => base_support z (a k) (b i))).hasCharts ha
  simpa only [Nat.cast_one, mul_one] using
    (show Tendsto (fun k => (a k).val) atTop (𝓝 0) from ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
