module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Definition

/-! # Removing the expectation of the spectator product -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open QFTInfra.LatticeMaximalCorrelation (shift)
open Shell.Visitor (Schedule physical)
open Visitor (field unitShell)
open Construction.Mesh.Grid (centered)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ} {n : ℕ → ℕ} {Y : Fin m → PointSource n} {y : Config 2 m}
    {R : ℕ → ℕ+} {Δ B C : ℝ} {F : Tensor → Point 2 → ℝ}

variable {A : Tensor} {X : Observable} {r : ℕ} {D : ℝ}

theorem template_mean (hc : HasCubicSymmetry ν) (Δ B : ℝ) (z : Spacing → Spacing)
    (w : ℕ+) (hA : A.IsSymm) : (∫ σ, template Δ B z w A σ ∂ν.toMeasure) = 0 := by
  have h (c : Part) : (∫ σ, template Δ B z w (component A c) σ ∂ν.toMeasure) = 0 := by
    rw [template_component_orbit Δ B z w A hA c]
    exact (admissible_template Δ B z w c).integral_orbitSum hc A
  have he : template Δ B z w A = template Δ B z w (component A .diagonal) +
      template Δ B z w (component A .shear) := by
    rw [← (template_linear _ _ _ _).map_add]
    simp only [component, add_sub_cancel]
  have hi (c : Part) := (template_bounded Δ B z w (component A c)).integrable ν
  rw [he]
  simp only [Pi.add_apply,integral_add (hi .diagonal) (hi .shear),h,zero_add]

theorem physical_mean (hν : IsFreeBoundaryState betaChi ν) (Δ B : ℝ) (z : Spacing → Spacing)
    (b : Spacing) (w : ℕ+) (hA : A.IsSymm) :
    (∫ σ, physical Δ B z b w A σ ∂ν.toMeasure) = 0 := by
  have he := congrArg (fun X : Observable => ∫ σ, X σ ∂ν.toMeasure)
    (Shell.Visitor.physical_eq Δ B z b w A).symm
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,
    template_mean (Threshold.reflected hν).1.cubic Δ B z w hA,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Shell.Visitor.ratio_pos Δ z b w).ne'

/-- Project onto the internal scalar sector and remove the vacuum term. -/
def reduced (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) : Observable :=
  centered ν (internalAverage X)

theorem reduced_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : IsBoundedObservable X) :
    IsBoundedObservable (reduced ν X) :=
  hX.internalAverage.sub (IsBoundedObservable.of_continuous continuous_const)

theorem reduced_support (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : DependsOn X (box r : Set Site)) : DependsOn (reduced ν X) (box r : Set Site) :=
  fun _ _ h => congrArg (· - _) (internalAverage_dependsOn hX h)

theorem reduced_invariant (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsCylinderProbe X) : Displacement.Invariant (reduced ν X) :=
  fun O σ τ he => congrArg (· - _) (hX.internalAverage.orthogonal O σ τ he)

theorem reduced_mean (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) : (∫ σ, reduced ν X σ ∂ν.toMeasure) = 0 := by
  simp only [reduced,centered,integral_sub (hX.internalAverage.integrable ν) (integrable_const _),
    integral_const,probReal_univ,one_smul,sub_self]

theorem reduced_pairing (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (Δ B : ℝ) (z : Spacing → Spacing)
    (b : Spacing) (w : ℕ+) (hA : A.IsSymm) (u : Site) :
    pairing ν X (shift u (physical Δ B z b w A)) =
      pairing ν (reduced ν X) (shift u (physical Δ B z b w A)) := by
  have hT := physical_scalar Δ B z b w A
  have hY := shift_scalar u hT
  have he := (Displacement.shift_mean hν hT.bounded.1 u).trans (physical_mean hν Δ B z b w hA)
  rw [pairing_average hν hX hY]
  simp only [pairing,reduced,centered,sub_mul]
  rw [integral_sub ((hX.internalAverage.mul hY.bounded).integrable ν)
    ((hY.bounded.integrable ν).const_mul _), integral_const_mul,he,mul_zero,sub_zero]

theorem mean_price (hc : Compact.ProductControl ν D) (hr : 2 ≤ r)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    |∫ σ, X σ ∂ν.toMeasure| ≤ D * prediction X r := by
  have ha : Compact.ApartAt ![(0:Site)] (fun _ => r) :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  have hb := hc (X := fun _ => X) (fun _ => hr) ha (fun _ => hX) (fun _ => hs)
  have ht (σ : SpinConfiguration 2) : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by
    funext x
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simpa only [Transfer.productWord, Fin.prod_univ_one,Matrix.cons_val_zero,ht,pow_one] using hb

theorem reduced_price (hc : Compact.ProductControl ν D) (hD : 0 < D) (hr : 2 ≤ r)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    prediction (reduced ν X) r ≤ (1 + D) * prediction X r := by
  let H := internalAverage X
  let k := fun _ : SpinConfiguration 2 => ∫ σ, H σ ∂ν.toMeasure
  have h : 0 < r := by omega
  have hb : IsBoundedObservable H := hX.internalAverage
  have hi : IsBoundedObservable k := .of_continuous continuous_const
  have hu : prediction k r ≤ D * prediction H r := by
    refine (prediction_le_integral h hi.1 (hi.integrable _)).trans ?_
    simpa only [k,integral_const,probReal_univ,one_smul] using
      (mean_price hc hr hb (internalAverage_dependsOn hs))
  have he := prediction_sub_le_of_integrable h hb.1 hi.1 (hb.integrable _) (hi.integrable _)
  refine (he.trans (add_le_add le_rfl hu)).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_left (Mesh.Root.prediction_internalAverage_le h hX hs) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
