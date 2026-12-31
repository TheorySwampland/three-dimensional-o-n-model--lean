module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Cost.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Physical

/-! The two near-contact exchange estimates on all sufficiently
deep samples. The source and both physical holes may be specified
after the constants are chosen. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Filter Critical Real Set NonGaussian Stress.Fixed
open Construction.Mesh (Parameters)
open Selection.Observation.Estimate
open Discrete (Raw vector signal)
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Table Template)
open Primitive (Control Family)
open Window.Ramp.Budget.Plan.Scale (State growth_of_contact)
open Rigid.Special.Source (primitive_error)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open Rigid.Special.Source.Reference (threshold outer)
open Rigid.Special.Source.Reference renaming spread → spanBound
open scoped Topology

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ β P : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {u : Ultrafilter ℕ}

theorem exchange (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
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
    {B p : ℝ} (S : Shell ν B g) (hd : 0 < d) (hg : 16*d ≤ g.c) (hp' : 0 < p) :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    ∃ J > (0:ℝ), ∃ ε > (0:ℝ), ∃ N : ℝ, ∀ y : Sample, Sample.Valid E y →
      N ≤ y.depth → y.ν ≤ ε →
      let M := atStep E y
      let l := exp (-(d*M))
      (atSample ν V X y (l^2)).NearExchange S M (Sample.size E y) l J p := by
  intro V
  obtain ⟨C,_,ε,he,N,h₁⟩ :=
    pair_window hν hk hc hr hp hA hsize hβ hP hu h hw hξ hf hO S hd hg hp'
  obtain ⟨J,hJ,h₂⟩ := S.exchange C
  refine ⟨J,hJ,ε,he,N,?_⟩
  intro y hy hn hr M l
  obtain ⟨h₃,h₄,h₅⟩ := h₁ y hy hn hr
  exact h₂ (F := atSample ν V X y (l^2)) rfl h₃ hf.access h₄ h₅

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
