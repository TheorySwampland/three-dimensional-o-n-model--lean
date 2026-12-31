module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Near.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lattice near-contact estimate applies beyond one
threshold for the entire class of bounded sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Near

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

theorem sampled (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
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
    (hs : Mixed.Single Z (Equator.Law.dimension G.p G.Q))
    {B U p : ℝ} (S : Frame.Shell ν B g) (hp' : 0 < p)
    (hU : ∀ x y, x ≠ y → Z.H 2 ![none,none] ![x,y] = vacuum U (y-x)) :
    ∃ C > (0:ℝ), Bound S p C U Z (Reference.profile Z) := by
  let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
  let w := limits E z b d q L J
  let R := frame ν V X z w
  let M := fun i => atStep E (z i)
  let a := Sample.size E ∘ z
  have h₀ := Cloud.sampled_route hν hk hc hr hp hA hsize hβ hP hu h hw hξ hf hO
    hz ht hv hul hd hg b q L J Z G hQ hs
  obtain ⟨C,hC,δ,hδ,N,hN⟩ := Frame.Visit.exchange hν hk hc hr hp hA hsize hβ hP hu
    h hw hξ hf hO S hd hg hp'
  have hl (i) : (w i).v = exp (-(d*M i)) := by simp only [w,limits,Lattice.Window.shrink,M,neg_mul]
  have he : ∀ᶠ i in u, (R i).NearExchange S (M i) (a i) (w i).v C p := by
    refine Eventually.filter_mono hul ?_
    filter_upwards [ht.eventually_ge_atTop N,hv.eventually_le_const hδ] with i hi hi'
    have hr' := hN (z i) (hz i) hi hi'
    change (Frame.Visit.atSample ν V X (z i) ((w i).v^2)).NearExchange S (M i) (a i) (w i).v C p
    rw [hl]
    exact hr'
  exact estimate h₀ Z hU S hp' hC ((tendsto_atStep hz ht).mono_left hul) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Near
end
