module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Reference.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Calibrate both the central and the distant coefficient on the
same visit. The price at every interior point can be charged at
the larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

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
open Motion (WindowBound)
open scoped Topology

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ β P : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {u : Ultrafilter ℕ}

theorem chart_reference (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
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
    {r σ : ℕ → ℝ} {t s n ε : ℝ} (hr' : Tendsto r u (𝓝 t)) (hs : Tendsto σ u (𝓝 s))
    (hs' : 0 < s) (H : WindowBound n) (hε : 0 < ε) {w : ℕ → Window}
    (hd : d ∈ Icc (0:ℝ) (1/8)) (hw' : ∀ i, (w i).L = exp (d*atStep E (z i))) :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    ∃ C > (0:ℝ), ChartReference u (frame ν V X z w) w (Sample.size E ∘ z) r σ n ε C := by
  intro V
  obtain ⟨C,hC,η,hη,_,ha⟩ := Frame.Visit.control hν hk hc hr hp hA hsize hβ hP hu h hw hξ hf hO
    Source.Reference.test_bump
  have hq : 0 < ε/4 := by positivity
  have he := Frame.Visit.window_count hν (by linarith only [E.power,hξ,h.unit] : E.β < 1)
    hq hC hη ha hz ht hv
  apply reference_of_shift hul hr' hs hs' H ((tendsto_atStep hz ht).mono_left hul) hd hw'
    (fun i => (hz i).size_pos) hε (by positivity : 0 < C*(1+exp (ε/4)/(ε/4)))
  filter_upwards [he.filter_mono hul] with i hi l hl
  exact hi ((w i).v^2) l hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
