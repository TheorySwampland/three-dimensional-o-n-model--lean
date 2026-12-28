module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Tail

/-!
# Replacing a local source by a bounded test

The truncation error is paid in the full-state first moment. Hence
one and the same bounded test works for all exterior signs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

open Report
open Construction.Displacement.Report (Window wall SingleBox)
open scoped Topology

variable {s : ℕ} {u d p a : ℝ} {V : PointSource n}
    {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

theorem bounded_test (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (hB : 0 < B) (he : (∫ σ, |wall r X σ - trim (wall r X) B σ| ∂ν.toMeasure) ≤ d) :
    ∃ F : Observable, IsBoundedObservable F ∧ DependsOn F (box r : Set Site) ∧
      (∀ σ, |F σ| ≤ 1) ∧ ∀ H : Observable, IsBoundedObservable H →
        DependsOn H {x | x ∉ box (2*r-1)} → (∀ σ, |H σ| ≤ 1) →
          |pairing ν X H - B * pairing ν F H| ≤ d := by
  let Y := wall r X
  let Z := trim Y B
  let F : Observable := fun σ => Z σ / B
  have hY : IsBoundedObservable Y := hX.gibbsAverage _
  have hZ : IsBoundedObservable Z := trim_bounded hY hB.le
  have hz : DependsOn Z (box r : Set Site) :=
    trim_support (Construction.Displacement.Report.support hX.1 hr hx) _
  have hu (σ) : |F σ| ≤ 1 := by
    rw [show F σ = Z σ / B from rfl, abs_div, abs_of_pos hB, div_le_iff₀ hB, one_mul]
    exact trim_le Y hB.le σ
  have hF : IsBoundedObservable F := ⟨hZ.1.div_const B, 1, hu⟩
  refine ⟨F, hF, fun _ _ h => congrArg (· / B) (hz h), hu, fun H hH hh hh' => ?_⟩
  have hh₀ : DependsOn H {x | x ∉ box (r-1)} :=
    hh.mono (show {x | x ∉ box (2*r-1)} ⊆ {x | x ∉ box (r-1)} from
      fun _ hv he => hv (Cut.box_subset (by omega) he))
  rw [pairing_wall hν hX hH hh₀, pairing, ← integral_const_mul]
  have hi := (hY.mul hH).integrable ν
  have hj := ((hF.mul hH).integrable ν).const_mul B
  erw [← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ he)
  refine integral_mono (hi.sub hj).abs ((hY.integrable ν).sub (hZ.integrable ν)).abs ?_
  intro σ
  change |Y σ * H σ - B * (Z σ / B * H σ)| ≤ |Y σ - Z σ|
  rw [← mul_assoc B, mul_div_cancel₀ _ hB.ne', ← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hh' σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low
end
