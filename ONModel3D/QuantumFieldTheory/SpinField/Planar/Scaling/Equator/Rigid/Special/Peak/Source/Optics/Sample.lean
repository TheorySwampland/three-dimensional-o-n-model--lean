module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Carry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Obtain the additive length drift on the same visits used
by the two physical holes. The calibration can be evaluated
with an arbitrary sequence of smoothing windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter Critical Real Set NonGaussian Stress.Fixed
open Construction.Mesh (Parameters)
open Selection.Observation.Estimate
open Discrete (vector signal)
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Table Template)
open Equator.Quiet.Profile.Primitive (Control Family)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame.Visit (windows span)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Source.Lattice (Window frame limits)
open scoped Topology

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ β P : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {u : Ultrafilter ℕ}

theorem sampled_drift (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Construction.Mesh.Rotation.Control ν R N)
    (hr : Construction.Mesh.Root.Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A)
    (hsize : κ*A*3 < 1) (hβ : 0 < β) (hP : 0 < P)
    (hu : Discrete.Change.Rigid.More.Uniform 2 ν (Construction.Mesh.Grid.Window.standard k hk)
      k D β P)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    {E : Correction Y F O f (signal (trajectory ν k hk D α κ A)) t₀}
    (hξ : E.β+E.β < ξ)
    (hf : Family g ν Y O' (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hul : (u : Filter ℕ) ≤ atTop)
    (hd : 0 < d) (hg : 16*d ≤ g.c) (w : ℕ → Window)
    (Z : Mixed.Table u ν (fun i => (z i).j) (stepReading E z (atVisit X z)))
    (G : Axis.Purity.Insert.Grid hν u (fun i => (z i).j))
    (hQ : G.Q ∈ primaryLaws ν G.F G.p)
    (hs : Mixed.Single Z (Equator.Law.dimension G.p G.Q)) :
    Deformation.Drift (Reference.profile Z) := by
  have h₁ := Frame.Visit.calibration hν hk hc hr hp hA hsize hβ hP hu h hw hξ hf hO
    hz ht hv hul w hd hg
  have hj : d ∈ Ioc (0:ℝ) g.c := ⟨hd,by linarith only [hd,hg]⟩
  have h₂ := Reference.physical_bound hν hf hO hz ht hv hul Z w hj
  have h₃ := Reference.observed hν hf hO hz ht hv hul Z w hj (Reference.calibrates Z G hQ hs)
  have ha : ∀ᶠ i in u, 0 < Sample.size E (z i) := .of_forall fun i => (hz i).size_pos
  intro s
  have he := (Reference.increment_limit h₁ ha h₃ s).2
  rw [Reference.linear h₁ h₂ ha (.of_forall fun _ => hν) h₃ hul s] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
