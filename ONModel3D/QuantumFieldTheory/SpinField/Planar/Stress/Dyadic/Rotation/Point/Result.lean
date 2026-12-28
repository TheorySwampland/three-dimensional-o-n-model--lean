module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Atlas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Curves
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Existence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Layer

/-!
# Quantitative point rotations from the three lattice spectral frames

All orders up to a growing power of N use the same spectral cutoff,
one ordered axis pair at a time. The constants of the chart bounds
and the power are independent of the normalization scale R.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open Scaling QFTInfra.Field.CorrelationFunction
open Real (exp)
open Grid (Law)

variable {ν : Law} {B R : ℝ}

namespace Angular

private theorem remaining_axis (t j : Fin 3) (h : t ≠ j) :
    ∃ k : Fin 3, t ≠ k ∧ j ≠ k := by
  fin_cases t <;> fin_cases j <;> first | contradiction | decide

theorem frames (hν : IsFreeBoundaryState betaChi ν) (hB : 0 < B)
    (hb : Cone.Pinch.Rows ν B) (hc : Spectrum.HasCut ν R) :
    Nonempty (Frames ν R (Real.sqrt (2*B))) := by
  have hf (t j : Fin 3) (h : t ≠ j) : Nonempty (Frame ν R (Real.sqrt (2*B)) t j) := by
    obtain ⟨k,htk,hjk⟩ := remaining_axis t j h
    obtain ⟨H,hg,hi,hh,K,ht,hk,L,D,π,hc'⟩ := hc t j k h htk hjk
    exact ⟨@Frame.mk ν R (Real.sqrt (2*B)) t j k h htk hjk H hg hi hh K ht hk L D π hc'
      (hb.cut hν hB L hc')⟩
  exact ⟨fun t j h => Classical.choice (hf t j h)⟩

/-- A single exponent works for every lattice law and sandwich constant. -/
theorem frame_estimate :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ A : ℝ, 0 < A →
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R →
    ∀ ν : Law, IsFreeBoundaryState betaChi ν → Frames ν R A →
    ∀ m : ℕ, (m:ℝ) ≤ 2*N^α → PlaneBound ν R N m := by
  obtain ⟨α,hα,hα',he⟩ := angular_estimate
  refine ⟨α,hα,hα',fun A hA => ?_⟩
  filter_upwards [eventually_ge_atTop (2000:ℝ), eventually_ge_atTop A, localCharts A hA,
    atlas 1000 (by norm_num), Shear.curves A hA,
    he (1000+1) 1000 10000 1000 (by norm_num) (by norm_num)]
    with N hN ha hc hb hg ht R hR ν hν P m hm
  have hn : 1 ≤ N := by linarith only [hN]
  have hs : N^α ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hn hα'.le).trans_eq (Real.rpow_one _)
  exact ht ν R m _ hν hR hm (reflection P hν hN hR hA ha)
    (hb R hR ν _ hν (hc R hR ν hν P)) (slides_of_frame P hν hN hR hA ha)
    (hg R hR ν hν P m (hm.trans (by linarith only [hs])))

end Angular

variable {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {F : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem planeBound_of_cut (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ F W K Δ)
    (hcut : ∀ R : ℝ, 1 ≤ R → Spectrum.HasCut ν R) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R →
        ∀ m : ℕ, (m:ℝ) ≤ 2*N^α → PlaneBound ν R N m := by
  obtain ⟨α,hα,hα',he⟩ := Angular.frame_estimate
  obtain ⟨B,hB,hb⟩ := Cone.Pinch.rows hν hS h
  refine ⟨α,hα,hα',?_⟩
  filter_upwards [he (Real.sqrt (2*B)) (by positivity)] with N hh R hR
  have hr := (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ N^200)).trans hR
  obtain ⟨P⟩ := Angular.frames hν hB hb (hcut R hr)
  exact hh R hR ν hν P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
