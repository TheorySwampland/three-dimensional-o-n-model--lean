module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Calibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical primitive and the stress window generate the
entire chain for the actual measured source. Its leading error
is still exponentially small after division by the signal. -/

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

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {u : Ultrafilter ℕ}

theorem sampled_slice (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    {E : Correction Y F O f (signal (trajectory ν k hk D α κ A)) t₀}
    (hξ : E.β+E.β < ξ)
    (hf : Family g ν Y O' (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hul : (u : Filter ℕ) ≤ atTop)
    (hd : 0 < d) (hg : 16*d ≤ g.c) (b q L J : ℝ) :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    let w := limits E z b d q L J
    let R := frame ν V X z w
    ∀ᶠ i in u, Slice (R i) g.cost (Sample.size E (z i)) (z i).ν
      (g.c*atStep E (z i)) (w i).v := by
  intro V w R
  obtain ⟨_,_,h₁⟩ := windows (g := g) hν hk hp hA h hw
  have h₂ := span hξ hz ht hd hg
  have hj : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hz i).depth_le) ht
  have he := primitive_error hz ht hv (div_pos g.rate (by norm_num : (0:ℝ) < 8))
  refine Eventually.filter_mono hul ?_
  filter_upwards [hj.eventually h₁,h₂,visit_primitive hf hO hz ht hv,
    he.eventually_le_const one_pos] with i hi hs hp' he'
  have hh := (hi hs).1
  have hx : 0 ≤ g.c*atStep E (z i) := by linarith only [hs.positive,hs.room]
  have hv' : (w i).v = exp (-(d*atStep E (z i))) := by
    simp only [w,limits,Window.shrink,neg_mul]
  refine ⟨fun T => ?_,(hz i).size_pos,
    (hz i).2.1,hx,?_,?_,le_rfl⟩
  · rw [hv']
    exact Frame.chain_of_primitive (F := R i) T hh.time hp' g.cost_pos.le (hz i).size_pos.le
      ⟨(hz i).1.1.le,(hz i).2.1⟩ le_rfl hh.room hx hs.inner hh.polar hh.read
  · rw [show g.c*atStep E (z i)/8 = g.c/8*atStep E (z i) by ring]
    exact (div_le_one (hz i).size_pos).mp he'
  rw [hv',exp_le_exp]
  linarith only [hs.room,hs.positive]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
