module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Test

/-!
# Transferring a bounded wall approximation to the original insertion

The source can vary with the mesh. Its large values enter the estimate
only through the first-moment error of truncating its conditional mean.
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

variable {e : ℝ}

theorem single_estimate (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (hB : 0 < B) (he : (∫ σ, |wall r X σ - trim (wall r X) B σ| ∂ν.toMeasure) ≤ e)
    (hd : 0 < d) (hN : noise.toMeasure ≪ volume)
    (hs : ∀ F : Observable, Measurable F → DependsOn F (box r : Set Site) →
      (∀ σ, |F σ| ≤ 1) → ∃ (U : Window ν C m r) (w : (Fin m → ℝ) → ℝ), Report.Test w 1 ∧
        (∫ σ, |wall (2*r) F σ - U.value noise w σ| ^ 2 ∂ν.toMeasure) ≤ d ^ 2)
    (ht : ∀ U : Window ν C m r, ∀ w, Report.Test w 1 →
      |pairing ν X (sign d ∘ U.value noise w)| ≤ e) :
    vacuum ν X (2*r) ≤ 3 * e + B * (3 * d) := by
  obtain ⟨F, hF, hf, hu, htest⟩ := bounded_test hν hr hX hx hB he
  obtain ⟨U, w, hw, herr⟩ := hs F hF.1 hf hu
  have hZ := IsBoundedObservable.of_continuous
    ((continuous_sign hd).comp (continuous_value U hN hw))
  have hz : DependsOn (sign d ∘ U.value noise w) {x | x ∉ box (2*r-1)} :=
    fun _ _ h => congrArg (sign d) (value_support U noise w h)
  have hp := (abs_le.mp (htest _ hZ hz (fun _ => sign_le hd _))).1
  have htest' := (abs_le.mp (ht U w hw)).2
  have hrep := mul_le_mul_of_nonneg_left (vacuum_report hν hd hN hr hF hf U hw herr) hB.le
  obtain ⟨H, hH, hh, hh', hval⟩ := vacuum_witness hν (by omega : 0 < 2*r) hX
    (dependsOn_box_mono (by omega) hx)
  have hdep : DependsOn H {x | x ∉ box (2*r-1)} :=
    hh.mono fun _ hv => (Finset.mem_sdiff.mp hv).2
  have hunit : ∀ σ, |H σ| ≤ 1 := fun σ => (hh' σ).le
  have hm := (abs_le.mp (htest H hH hdep hunit)).2
  have hbound := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (pairing_le_vacuum hν hF hH hdep hunit)) hB.le
  linarith only [hval, hm, hbound, hrep, hp, htest']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low
end
