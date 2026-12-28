module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Extract

/-!
# Global identification of the active stress

Any analytic cluster point agrees on the dense probes of the reflection
region. Analytic continuation therefore identifies the limit at every
separated configuration, including all exterior derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

variable {s : ℕ → ℝ} {w : ℕ → Config 2 (m+1)} {v : Config 2 (m+1)}

theorem moving_candidate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hA : A.IsSymm) (B : ℝ) (l : Fin m → Fin 2)
    {H : Config 2 (m+1) → ℝ} (hH : Candidate (value G c Δ B A l) H)
    (I : List (Fin m × Fin 3)) (hs : Tendsto s atTop (𝓝[>] 0))
    (hv : v ∈ domain m) (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => jet (finite G c Δ B A l (s j)) I (w j)) atTop (𝓝 (jet H I v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hn'
  obtain ⟨ψ,hψ,hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn')
  obtain ⟨φ,_,U,hU,hu⟩ := extract hν hS h ht hn hd hG hA B l I
    (hs.comp hψ) hv (hw.comp hψ)
  rw [hU.jet_unique hH hv I] at hu
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hu ε hε).exists
  exact hbad (φ j) hj

theorem identified (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hA : A.IsSymm) (B : ℝ) (l : Fin m → Fin 2) :
    Candidate (value G c Δ B A l) (value G c Δ B A l) := by
  obtain ⟨u,hu⟩ := Shell.Outside.nonempty m
  have hs : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun j => show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity⟩
  obtain ⟨_,_,H,hH,_⟩ := extract hν hS h ht hn hd hG hA B l [] hs
    (show u ∈ domain m from Shell.Outside.subset m hu) tendsto_const_nhds
  have he (v : Config 2 (m+1)) (hv : v ∈ domain m) : H v = value G c Δ B A l v := by
    have hh : Tendsto (fun t => finite G c Δ B A l t v) (𝓝[>] 0) (𝓝 (H v)) := by
      refine tendsto_iff_seq_tendsto.mpr fun t ht' => ?_
      simpa only [jet_nil] using! moving_candidate hν hS h ht hn hd hG hA B l hH []
        ht' hv tendsto_const_nhds
    exact hh.limUnder_eq.symm
  refine ⟨fun v hv => (hH.analytic v hv).congr ?_, fun _ => rfl⟩
  exact ((open_domain m).eventually_mem hv).mono he

theorem moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hA : A.IsSymm) (B : ℝ) (l : Fin m → Fin 2) (I : List (Fin m × Fin 3))
    (hs : Tendsto s atTop (𝓝[>] 0)) (hv : v ∈ domain m) (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => jet (finite G c Δ B A l (s j)) I (w j)) atTop
      (𝓝 (jet (value G c Δ B A l) I v)) :=
  moving_candidate hν hS h ht hn hd hG hA B l
    (identified hν hS h ht hn hd hG hA B l) I hs hv hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
