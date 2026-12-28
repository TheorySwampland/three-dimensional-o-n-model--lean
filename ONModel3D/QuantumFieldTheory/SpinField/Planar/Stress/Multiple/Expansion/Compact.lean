module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Extract

/-! Recover all center derivatives and real analyticity from pointwise
values of separated products. The input widths can shrink at arbitrary
relative rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Fixed Fixed.Construction
open NonGaussian Scaling MeasureTheory QFTInfra.Field.CorrelationFunction
open Fixed.Construction.ContactGrid
open Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Fixed.Shell.Visitor (physical labels sites points width)
open Insertion.Radial (dir)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {m n k : ℕ} {a : ℕ → Spacing}

variable {A : Fin k → Tensor} {l : Fin m → Fin 2} {w : ℕ → Fin k → ℝ}
    {H : Config 2 (k+m) → ℝ} {x : Config 2 (k+m)} {u : ℕ → Config 2 (k+m)}

theorem Pointwise.witness (hp : Pointwise K Δ B A l H)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (x : Config 2 (k+m)) (hx : Function.Injective x) :
    ∃ L, Witness H L ∧ H x = L x := by
  let w : ℕ → Fin k → ℝ := fun j _ => 1 / ((j:ℝ) + 1)
  have hw : Shrinks w := fun _ => tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun j =>
      show (0:ℝ) < 1 / ((j:ℝ) + 1) by positivity⟩
  obtain ⟨ψ,hψ,L,hL,he⟩ := extract hν hS h ht hp [] hw hx (u := fun _ => x) tendsto_const_nhds
  exact ⟨L,hL,tendsto_nhds_unique ((hp w hw x hx).comp hψ) he⟩

theorem Pointwise.analytic (hp : Pointwise K Δ B A l H)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hx : Function.Injective x) : AnalyticAt ℝ H x := by
  obtain ⟨L,hL,_⟩ := hp.witness hν hS h ht x hx
  refine (hL.analytic x hx).congr ?_
  filter_upwards [(isOpen_injective_config _).mem_nhds hx] with y hy
  exact hL.derivatives (hp.witness hν hS h ht) hy []

theorem Pointwise.moving (hp : Pointwise K Δ B A l H)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (I : List (Fin (k+m) × Fin 3)) (hw : Shrinks w)
    (hx : Function.Injective x) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun j => derivatives I (packed K Δ B A (w j) l) (u j))
      atTop (𝓝 (derivatives I H x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  have hw' : Shrinks (w ∘ φ) := fun i => (hw i).comp hφ
  obtain ⟨ψ,_,L,hL,he⟩ := extract hν hS h ht hp I hw' hx (hu.comp hφ)
  rw [hL.derivatives (hp.witness hν hS h ht) hx I] at he
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  exact hbad (ψ j) hj

theorem shrinks_of_tendsto
    (hw : Tendsto w atTop (𝓝[Set.pi Set.univ (fun _ : Fin k => Set.Ioi (0:ℝ))] 0)) :
    Shrinks w := by
  intro i
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact tendsto_pi_nhds.mp (hw.mono_right nhdsWithin_le_nhds) i
  filter_upwards [hw.eventually self_mem_nhdsWithin] with j hj
  exact hj i (Set.mem_univ _)

theorem Pointwise.uniform (hp : Pointwise K Δ B A l H)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (I : List (Fin (k+m) × Fin 3))
    {L : Set (Config 2 (k+m))} (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y) :
    TendstoUniformlyOn (fun w => derivatives I (packed K Δ B A w l)) (derivatives I H)
      (𝓝[Set.pi Set.univ (fun _ : Fin k => Set.Ioi (0:ℝ))] 0) L := by
  refine tendstoUniformlyOn_of_seq_tendstoUniformlyOn fun w hw =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  push Not at hbad
  choose u hu hε' using hbad
  obtain ⟨x,hx,ψ,hψ,he⟩ := hL.tendsto_subseq hu
  have hd := hi x hx
  have h₁ := hp.moving hν hS h ht I
    (shrinks_of_tendsto (hw.comp (hφ.comp hψ.tendsto_atTop))) hd he
  have h₂ := (Fixed.Gap.Compact.analytic_derivatives
    (hp.analytic hν hS h ht hd) I).continuousAt.tendsto.comp he
  have hl := h₂.dist h₁
  rw [dist_self] at hl
  obtain ⟨j,hj⟩ := (hl.eventually_lt_const hε).exists
  exact (hε' (ψ j)).not_gt hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
