module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Calibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Join the physical signed calibration and the common wall
chain to the measured magnetic amplitude at one primary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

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

theorem sampled_route (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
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
    (hd : 0 < d) (hg : 16*d ≤ g.c) (b q L J : ℝ)
    (Z : Mixed.Table u ν (fun i => (z i).j) (stepReading E z (atVisit X z)))
    (G : Axis.Purity.Insert.Grid hν u (fun i => (z i).j))
    (hQ : G.Q ∈ primaryLaws ν G.F G.p)
    (hs : Mixed.Single Z (Equator.Law.dimension G.p G.Q)) :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    let w := limits E z b d q L J
    Route u (frame ν V X z w) ν (Sample.size E ∘ z) (Sample.ν ∘ z)
      (fun i => g.c*atStep E (z i)) (fun i => (w i).v) g.cost (Reference.profile Z) := by
  intro V w
  have h₁ := Frame.Visit.calibration hν hk hc hr hp hA hsize hβ hP hu h hw hξ hf hO
    hz ht hv hul w hd hg
  have h₂ := Reference.sampled hν hf hO hz ht hv hul Z w
    ⟨hd,by linarith only [hd,hg]⟩ G hQ hs h₁
  have h₃ := sampled_slice hν hk hp (zero_lt_one.trans hA).le h hw hξ hf hO
    hz ht hv hul hd hg b q L J
  exact ⟨setup hν hf hO hz ht hv hul hd b q L J,
    smooth_radius hz ht hul (hg.trans (g.rate_le ⟨g.rate,le_rfl⟩)) ν V X b q L J,
    h₂,hv.mono_left hul,(holes hz ht hul hd le_rfl q L J).2.1,h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
