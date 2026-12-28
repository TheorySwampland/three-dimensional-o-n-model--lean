module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity

/-! # The shell identity for a general special conformal parameter -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Sphere (Reading)
open scoped Classical

variable {m : ℕ} {l : Fin m → Fin 2} {y : Config 2 m} {T : Moving} {F : Reading}
    {x p : Point 2} {r R Δ : ℝ} {g k : RealTest} {a : Fin 3}

/-- Each magnetic point strictly outside the annulus contributes its own
special conformal derivative. The points inside the inner ball do not
contribute. No differentiability assumption on the source is required. -/
theorem Law.global_flux (h : Law punctured Δ F T) (hT : Regular T)
    (hfar : Global.Vanishes T) (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y))
    (b : Point 2) (hr : 0 < r) (he : ∀ i, radius (y i) < r ∨ 2*r < radius (y i)) :
    (∑ i, if 2*r < radius (y i) then
      ∑ a, b a * legAction Δ (F m l) y i a else 0) =
      -(r^4 * ∫ u in unitShell, T m (strain (field b) u) l (r • u) y) := by
  have hs : Global.ClearShell y r := he
  have hi (a : Fin 3) :
      IntegrableOn (fun u => T m (strain (pulse a) u) l (r • u) y) unitShell := by
    apply ContinuousOn.integrableOn_compact compact_unitShell
    intro u hu
    have hD : Continuous (strain (pulse a)) :=
      continuous_matrix (strain_isWindow (pulse_compact a)).continuous_entry
    have hx : Continuous (fun z : Point 2 => r • z) := by fun_prop
    exact hT.tendsto l hD.continuousWithinAt hx.continuousWithinAt tendsto_const_nhds
      (.of_forall fun _ => strain_symm ..) (strain_symm ..) (hs.separated hy hr hu)
  have hf : (∫ u in unitShell, T m (strain (field b) u) l (r • u) y) =
      ∑ a, b a * ∫ u in unitShell, T m (strain (pulse a) u) l (r • u) y := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun a _ => (hi a).const_mul (b a))]
    apply setIntegral_congr_fun compact_unitShell.measurableSet
    intro u hu
    obtain ⟨L,hL⟩ := hT.linear l _ _ (hs.separated hy hr hu)
    have hA : strain (field b) u = ∑ a, b a • strain (pulse a) u := by
      ext j k
      simp only [field_strain,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    simp_rw [hL _ (strain_symm _ _)]
    rw [hA,map_sum]
    simp only [map_smul,smul_eq_mul]
  calc
    _ = ∑ a, b a * ∑ i, if 2*r < radius (y i) then legAction Δ (F m l) y i a else 0 := by
      simp only [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h' : 2*r < radius (y i) <;> simp [h']
    _ = _ := by
      simp only [Global.axis_flux h hT hfar l hy _ hr hs,hf,Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {B p : ℝ}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem vanishes_mixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G) (B : ℝ) :
    Global.Vanishes (mixed G c Δ B) :=
  fun {_} l {_} hy b => infinity hν hS h ht hn hd hG B b l hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
