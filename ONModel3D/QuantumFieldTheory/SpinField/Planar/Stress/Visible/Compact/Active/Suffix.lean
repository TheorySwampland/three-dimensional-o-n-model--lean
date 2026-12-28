module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Action

/-!
# Special conformal derivatives restricted to the exterior word

Keep a magnetic prefix fixed, allowing its positions to vary only as
parameters. Coordinate convergence then transfers to every finite
composition of the special conformal differential on the suffix.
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


variable {k m : ℕ}

abbrev Triple (k m : ℕ) := Point 2 × Config 2 k × Config 2 m

def join (q : Triple k m) : Config 2 ((k+m)+1) :=
  Fin.cons q.1 (Fin.append q.2.1 q.2.2)

theorem continuous_join : Continuous (join (k := k) (m := m)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact continuous_fst
  | succ i =>
    cases i using Fin.addCases with
    | left i =>
      simp only [join, Fin.cons_succ, Fin.append_left]
      exact (continuous_apply _).comp continuous_snd.fst
    | right i =>
      simp only [join, Fin.cons_succ, Fin.append_right]
      exact (continuous_apply _).comp continuous_snd.snd

def suffix (H : Config 2 ((k+m)+1) → ℝ) (q : Triple k m) (y : Config 2 m) : ℝ :=
  H (Fin.cons q.1 (Fin.append q.2.1 y))

def output (Δ : ℝ) (ds : List (Point 2)) (H : Config 2 ((k+m)+1) → ℝ)
    (q : Triple k m) : ℝ := Visitor.actions Δ ds (suffix H q) q.2.2

variable {q : Triple k m} {H : Config 2 ((k+m)+1) → ℝ}

theorem suffix_analytic (h : AnalyticAt ℝ H (join q)) :
    AnalyticAt ℝ (suffix H q) q.2.2 := by
  unfold join at h
  exact (h.comp (prepend_analytic q.1 (Fin.append q.2.1 q.2.2))).comp
    (append_analytic q.2.1 q.2.2)

theorem suffix_jet (h : AnalyticAt ℝ H (join q)) (I : List (Fin m × Fin 3)) :
    derivatives I (suffix H q) q.2.2 = jet H (skip k I) (join q) := by
  unfold join at h
  have he : AnalyticAt ℝ (fun z : Config 2 (k+m) => H (Fin.cons q.1 z))
      (Fin.append q.2.1 q.2.2) :=
    h.comp (prepend_analytic q.1 (Fin.append q.2.1 q.2.2))
  simpa only [suffix, jet, join, Fin.cons_zero, Fin.tail_cons] using!
    derivatives_append he I

theorem output_tendsto {ι : Type*} {f : Filter ι} {w : ι → Triple k m}
    {U : ι → Config 2 ((k+m)+1) → ℝ} (h : AnalyticAt ℝ H (join q))
    (hu : ∀ᶠ j in f, AnalyticAt ℝ (U j) (join (w j)))
    (hw : Tendsto w f (𝓝 q))
    (ht : ∀ I, Tendsto (fun j => jet (U j) I (join (w j))) f (𝓝 (jet H I (join q))))
    (Δ : ℝ) (ds : List (Point 2)) :
    Tendsto (fun j => output Δ ds (U j) (w j)) f (𝓝 (output Δ ds H q)) := by
  refine Expr.actions_tendsto (G := fun j => suffix (U j) (w j)) (suffix_analytic h)
    (hu.mono fun _ hj => suffix_analytic hj) hw.snd_nhds.snd_nhds ?_ Δ ds
  intro I
  rw [suffix_jet h]
  exact (ht (skip k I)).congr' (hu.mono fun _ hj => (suffix_jet hj I).symm)

theorem output_continuousAt (h : AnalyticAt ℝ H (join q)) (Δ : ℝ) (ds : List (Point 2)) :
    ContinuousAt (output Δ ds H) q :=
  output_tendsto (U := fun _ => H) h
    ((continuous_join.tendsto q).eventually h.eventually_analyticAt)
    tendsto_id (fun I => (jet_analytic h I).continuousAt.tendsto.comp (continuous_join.tendsto q)) Δ ds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
