module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Pointwise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Sample

/-! Choose a common refining sequence of meshes after the widths
are fixed. The lattice schedule estimates, the chosen derivative
and all dense probes are imposed on the same diagonal. -/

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

open TopologicalSpace
open Fixed.Gap.Compact (pointLimit)
open Fixed.Shell.Visitor (Row Schedule)

variable {A : Fin k → Tensor} {l : Fin m → Fin 2} {w : ℕ → Fin k → ℝ}
    {H : Config 2 (k+m) → ℝ} {x : Config 2 (k+m)} {u : ℕ → Config 2 (k+m)}

def test (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (Δ B : ℝ)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) (I : List (Fin (k+m) × Fin 3))
    (w : Fin k → ℝ) (j : ℕ) : Config 2 (k+m) → ℝ :=
  grid (mesh j) (lattice ν z Δ B (mesh j) (radii w (mesh j)) A l) I

theorem side_tendsto {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝[>] 0)) :
    Tendsto (fun j => side (f j)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [side, zero_div] using
      (hf.mono_right nhdsWithin_le_nhds).div_const (Real.sqrt 2)
  filter_upwards [hf.eventually self_mem_nhdsWithin] with j hj
  exact side_pos hj

theorem test_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Fin k → Tensor)
    (l : Fin m → Fin 2) (I : List (Fin (k+m) × Fin 3)) (hw : Shrinks w)
    (hx : Function.Injective x) (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ r in atTop, Tendsto (fun j => test ν z Δ B A l I (w r) j (u r)) atTop
      (𝓝 (derivatives I (packed K Δ B A (w r) l) (u r))) := by
  have hp : ∀ᶠ r in atTop, ∀ i, 0 < w r i :=
    eventually_all.mpr fun i => (hw i).eventually self_mem_nhdsWithin
  filter_upwards [clear_packed hw hx hu, hp] with r hc hr
  exact (lattice_matched hν hS h mesh_vanishing A l B hr hc).grid mesh_vanishing I

theorem dense_tests (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : Pointwise K Δ B A l H)
    (hw : Shrinks w) (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ j in atTop,
      dist (checkAt (test ν z Δ B A l [] (w r) j) i) (checkAt H i) < ε := by
  let y := denseSeq (Config 2 (k+m)) i
  by_cases hi : Function.Injective (denseSeq (Config 2 (k+m)) i)
  · simp only [checkAt, ite_eq_left hi]
    filter_upwards [test_limit hν hS h B A l [] hw hi (u := fun _ => y) tendsto_const_nhds,
      Metric.tendsto_nhds.mp (hp w hw y hi) ε hε] with r hr he
    exact hr.eventually (Metric.isOpen_ball.mem_nhds he)
  simpa only [checkAt, ite_eq_right hi, dist_self, eventually_const] using hε

theorem extract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hp : Pointwise K Δ B A l H) (I : List (Fin (k+m) × Fin 3))
    (hw : Shrinks w) (hx : Function.Injective x) (hu : Tendsto u atTop (𝓝 x)) :
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ ∃ L, Witness H L ∧
      Tendsto (fun j => derivatives I (packed K Δ B A (w (ψ j)) l) (u (ψ j)))
        atTop (𝓝 (derivatives I L x)) := by
  obtain ⟨C,hC,hr⟩ := Shell.Visitor.rows hν hS h ht B mesh_vanishing
  let P := fun i r j => ∀ b, Row Δ B z C i (mesh j) (radii (w r) (mesh j) b)
  let g := fun r j => test ν z Δ B A l I (w r) j (u r)
  let d := fun r => derivatives I (packed K Δ B A (w r) l) (u r)
  let f := fun i r j => checkAt (test ν z Δ B A l [] (w r) j) i
  have hP (i) : ∀ᶠ r in atTop, ∀ᶠ j in atTop, P i r j := by
    have hv : ∀ᶠ r in atTop, ∀ b, ∀ᶠ j in atTop,
        Row Δ B z C i (mesh j) (radii (w r) (mesh j) b) :=
      eventually_all.mpr fun b => (side_tendsto (hw b)).eventually (hr i)
    exact hv.mono fun _ h' => eventually_all.mpr h'
  obtain ⟨ψ,φ,hψ,hφ,hR,he,hq⟩ := Fixed.Gap.Compact.Active.select P g d f (checkAt H) hP
    (test_limit hν hS h B A l I hw hx hu) (dense_tests hν hS h hp hw)
  let R := fun j => radii (w (ψ j)) (mesh (φ j))
  have hs (i) : Schedule Δ B z (mesh ∘ φ) (fun j => R j i) C :=
    Shell.Visitor.schedule_of_rows hC tendsto_id (.of_forall fun j => hR j i)
  have hc := scheduled_charts hν hS h ht hφ hs A l
  obtain ⟨hL,hg⟩ := checked (mesh_vanishing.comp hφ) hc (H := H) hq I hx (hu.comp hψ)
  refine ⟨ψ,hψ,_,hL,?_⟩
  have hg' : Tendsto (fun j => g (ψ j) (φ j)) atTop
      (𝓝 (derivatives I (pointLimit (mesh ∘ φ)
        (fun j => lattice ν z Δ B (mesh (φ j)) (R j) A l)) x)) := hg
  have hf := hg'.sub he
  simp only [sub_sub_cancel,sub_zero] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
