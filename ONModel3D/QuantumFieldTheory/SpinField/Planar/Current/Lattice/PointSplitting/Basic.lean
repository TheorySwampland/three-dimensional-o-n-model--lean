module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-!
# Local readings of one slot

Every slot is the translate of a bounded observable at the origin. The
pair is supported in the box whose radius is the length rounded up.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed
open Stress.Fixed.Gap.Screen.Flow (atom atom_local atom_shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

/-- Unit vector from the starting site to the endpoint. -/
def direction (ξ : Site) : Point 2 :=
  (radius (displacement ξ))⁻¹ • displacement ξ

/-- Length of a pair, rounded up. -/
def reach (ξ : Site) : ℕ := ⌈radius (displacement ξ)⌉₊

/-- Bond currents at the origin contracted with a vector. -/
def directed (v : Point 2) : Observable := ∑ i, v i • atom i

/-- The reading of a slot at the origin, in physical units. -/
def origin (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : Spacing) (k : ℕ) : Slot → Observable
  | .inl i => (z a).val • fun σ : SpinConfiguration 2 => (σ 0).val i
  | .inr c => c.value ν a k 0

theorem coordinate_le (ξ : Site) (i : Fin 3) : |(ξ i : ℝ)| ≤ radius (displacement ξ) :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => displacement ξ j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem mem_reach (ξ : Site) : ξ ∈ box (reach ξ) := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp ?_)
  have h := (coordinate_le ξ i).trans (Nat.le_ceil _)
  rw [← Int.cast_abs] at h
  exact_mod_cast h

theorem zero_mem_box (r : ℕ) : (0 : Site) ∈ box r :=
  Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨by simp, by simp⟩

theorem pair_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) :
    IsBoundedObservable (pair ν ξ 0) := by
  have he : pair ν ξ 0 = (4 * Real.pi * axialCoefficient ν 0 (reach ξ) /
      (radius (displacement ξ) ^ 2 * twoPoint ν ξ)) •
      ((fun σ : SpinConfiguration 2 => (σ 0).val 0 * (σ ξ).val 1) -
        fun σ : SpinConfiguration 2 => (σ 0).val 1 * (σ ξ).val 0) := by
    funext σ
    rw [pair, show (0 : Site) + ξ = ξ from zero_add ξ]
    rfl
  rw [he]
  exact (((coordinate_bounded 0 0).mul (coordinate_bounded ξ 1)).sub
    ((coordinate_bounded 0 1).mul (coordinate_bounded ξ 0))).smul _

theorem pair_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) :
    DependsOn (pair ν ξ 0) (box (reach ξ) : Set Site) := by
  intro σ τ h
  have h₀ := h 0 (zero_mem_box _)
  have h₁ := h (0 + ξ) (by rw [zero_add]; exact mem_reach ξ)
  simp only [pair, h₀, h₁]

theorem pair_translate (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ x : Site)
    (σ : SpinConfiguration 2) : pair ν ξ x σ = pair ν ξ 0 (QFTInfra.Lattice.MaximalCorrelation.translate x σ) := by
  simp only [pair, QFTInfra.Lattice.MaximalCorrelation.translate, zero_add, add_zero]

theorem atom_translate (i : Fin 3) (x : Site) (σ : SpinConfiguration 2) :
    Current.bond betaChi i x σ = atom i (QFTInfra.Lattice.MaximalCorrelation.translate x σ) := by
  simp only [atom, Current.bond, StatisticalMechanics.Stiffness.current,
    QFTInfra.Lattice.MaximalCorrelation.translate, zero_add, add_zero]

theorem directed_bounded (v : Point 2) : IsBoundedObservable (directed v) := by
  rw [show directed v = fun σ => ∑ i, (v i • atom i) σ by
    funext σ; exact Finset.sum_apply σ _ _]
  exact IsBoundedObservable.sum _ fun i => (atom_local i).bounded.smul _

theorem directed_local (v : Point 2) : DependsOn (directed v) (box 1 : Set Site) := by
  intro σ τ h
  simp only [directed, Finset.sum_apply, Pi.smul_apply, (atom_local _).depends h]

theorem directed_sub (v w : Point 2) : directed (v - w) = directed v - directed w := by
  simp only [directed, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem directed_axis (i : Fin 3) : directed (Pi.single i 1) = atom i := by
  rw [directed, Finset.sum_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
    (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same, one_smul]

theorem observable_origin (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (k : ℕ) (a : Spacing) (l : Slot) (x : Site) (σ : SpinConfiguration 2) :
    observable ν z k a l x σ = origin ν z a k l (QFTInfra.Lattice.MaximalCorrelation.translate x σ) := by
  cases l with
  | inl i =>
    simp [observable, origin, spinValue, QFTInfra.Lattice.MaximalCorrelation.translate,
      Pi.single_apply]
  | inr c =>
    cases c with
    | bond i =>
      simp only [observable, origin, Probe.value]
      rw [atom_translate]
      rfl
    | pair ξ =>
      simp only [observable, origin, Probe.value]
      rw [pair_translate]

theorem current_origin (z : Spacing → Spacing) (a : Spacing) (v : Point 2) (x : Site)
    (σ : SpinConfiguration 2) :
    Current.observable z a (.inr ((), v)) x σ =
      ((a.val⁻¹ ^ 2) • directed v) (QFTInfra.Lattice.MaximalCorrelation.translate x σ) := by
  simp only [Current.observable, directed, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    atom_translate]

theorem polarization_bond (k : ℕ) (i : Fin 3) :
    (Probe.bond i).polarization k = Pi.single i 1 := by
  have hd : displacement (Pi.single i 1) = Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst j
      simp [displacement]
    · simp [displacement, Pi.single_eq_of_ne h]
  have hr : radius (Pi.single i 1 : Point 2) = 1 := by
    rw [radius, Finset.sum_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h])
      (fun h => (h (Finset.mem_univ i)).elim)]
    simp
  simp only [Probe.polarization, Probe.offset, hd, hr, inv_one, one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
