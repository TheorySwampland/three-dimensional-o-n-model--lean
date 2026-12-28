module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Analytic

/-!
# Compact convergence of the active stress and its exterior derivatives

The limit and every derivative are locally analytic on the separated
domain. The moving-center statement therefore gives convergence uniform
on every compact subset.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff


variable {m : ℕ}

/-- The compact criterion for a scalar reading. -/
theorem uniform_of_moving {E : Type} [MetricSpace E] {L : Set E} (hL : IsCompact L)
    {F : ℝ → E → ℝ} {H : E → ℝ}
    (hc : ∀ x ∈ L, ContinuousAt H x)
    (ht : ∀ {s : ℕ → ℝ} {w : ℕ → E} {v : E}, Tendsto s atTop (𝓝[>] 0) → v ∈ L →
      Tendsto w atTop (𝓝 v) → Tendsto (fun j => F (s j) (w j)) atTop (𝓝 (H v))) :
    TendstoUniformlyOn F H (𝓝[>] (0 : ℝ)) L := by
  refine tendstoUniformlyOn_of_seq_tendstoUniformlyOn fun s hs =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  by_contra hbad
  obtain ⟨φ,hφ,hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hbad)
  push Not at hbad
  choose w hw hε' using hbad
  obtain ⟨v,hv,ψ,hψ,hu⟩ := hL.tendsto_subseq hw
  have h₁ := ht (hs.comp (hφ.comp hψ.tendsto_atTop)) hv hu
  have h₂ := (hc v hv).tendsto.comp hu
  have he := h₂.dist h₁
  rw [dist_self] at he
  obtain ⟨j,hj⟩ := (he.eventually_lt_const hε).exists
  exact (hε' (ψ j)).not_gt hj

theorem join_analytic (p : Point 2 × Config 2 m) :
    AnalyticAt ℝ (fun v : Point 2 × Config 2 m => (Fin.cons v.1 v.2 : Config 2 (m+1))) p := by
  refine (analyticAt_pi_iff (f := fun i (v : Point 2 × Config 2 m) =>
    (Fin.cons v.1 v.2 : Config 2 (m+1)) i)).mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact (ContinuousLinearMap.fst ℝ (Point 2) (Config 2 m)).analyticAt _
  | succ i =>
    simp only [Fin.cons_succ]
    exact (ContinuousLinearMap.proj i : Config 2 m →L[ℝ] Point 2).analyticAt _ |>.comp
      ((ContinuousLinearMap.snd ℝ (Point 2) (Config 2 m)).analyticAt _)

theorem jet_analytic {H : Config 2 (m+1) → ℝ} {v : Config 2 (m+1)}
    (h : AnalyticAt ℝ H v) (I : List (Fin m × Fin 3)) : AnalyticAt ℝ (jet H I) v :=
  (analytic_derivatives h (liftIndex I)).congr
    (h.eventually_analyticAt.mono fun _ hu => (jet_eq hu I).symm)

theorem jet_value (G : QFTInfra.CFT.ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ)
    (A : Tensor) (l : Fin m → Fin 2) (x : Point 2) (y : Config 2 m)
    (I : List (Fin m × Fin 3)) :
    jet (value G c Δ B A l) I (Fin.cons x y) = derivatives I (active G c Δ B A l x) y := by
  simp only [jet, value, Fin.cons_zero, Fin.tail_cons]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Active

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem active_analytic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hA : A.IsSymm) (B : ℝ) (l : Fin m → Fin 2)
    (hi : Function.Injective (withCenter (Fin.cons x y))) :
    AnalyticAt ℝ (fun q : Point 2 × Config 2 m => active G c Δ B A l q.1 q.2) (x,y) := by
  have ha := (identified hν hS h ht hn hd hG hA B l).analytic (Fin.cons x y) hi
  simpa only [Function.comp_def, value, Fin.cons_zero, Fin.tail_cons] using
    ha.comp (x := (x,y)) (f := fun z : Point 2 × Config 2 m =>
      (Fin.cons z.1 z.2 : Config 2 (m+1))) (join_analytic (x,y))

theorem active_analytic_y (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hA : A.IsSymm) (B : ℝ) (l : Fin m → Fin 2)
    (hi : Function.Injective (withCenter (Fin.cons x y))) :
    AnalyticAt ℝ (active G c Δ B A l x) y := by
  have ha := (identified hν hS h ht hn hd hG hA B l).analytic (Fin.cons x y) hi
  simpa only [Function.comp_def, value, Fin.cons_zero, Fin.tail_cons] using
    ha.comp (prepend_analytic x y)

theorem active_derivatives (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hA : A.IsSymm) (B : ℝ) (l : Fin m → Fin 2)
    (I : List (Fin m × Fin 3)) {L : Set (Point 2 × Config 2 m)} (hL : IsCompact L)
    (hi : ∀ q ∈ L, Function.Injective (withCenter (Fin.cons q.1 q.2))) :
    TendstoUniformlyOn (fun t q =>
      derivatives I (split G c Δ B 1 ![A] ![q.1] ![t] m l) q.2)
      (fun q => derivatives I (active G c Δ B A l q.1) q.2) (𝓝[>] (0 : ℝ)) L := by
  refine uniform_of_moving hL ?_ ?_
  · intro q hq
    have ha := (identified hν hS h ht hn hd hG hA B l).analytic
      (Fin.cons q.1 q.2) (hi q hq)
    simpa only [Function.comp_def, jet_value] using
      ((jet_analytic ha I).comp (x := q) (f := fun z : Point 2 × Config 2 m =>
        (Fin.cons z.1 z.2 : Config 2 (m+1))) (join_analytic q)).continuousAt
  intro s w v hs hv hw
  have he := moving hν hS h ht hn hd hG hA B l I hs
    (show Fin.cons v.1 v.2 ∈ domain m from hi v hv)
    ((join_analytic v).continuousAt.tendsto.comp hw)
  simpa only [Function.comp_apply, jet_finite, jet_value, Fin.cons_zero, Fin.tail_cons] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
