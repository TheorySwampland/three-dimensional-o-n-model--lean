module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Track

/-! A genuine zero-time lattice action on the vacuum determines
both positive-time tracks. The near slit uses the adjoint action
because the physical table is oriented in reverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model

open Filter Function
open scoped Topology
open Selection.Threshold (Fiber)
open Mixing (RegularHeat Resolution transition transition_embed_pow transition_bound)
open Delete.Exterior (Motion System)
open Cross.Ratio (frame)
open Cross.Plane (embed heat State)
open ContinuousLinearMap (adjoint)
open Disk (Lattice Tracks origin)
open Disk.Cone (Realizes)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {x y : Resolution P}
  {w : P.E} {a b : ℝ} {J : ℕ}

theorem tracks (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
    (ha : 0 < a) {v : ι → State} (hv : Realizes (frame A G a) v w)
    (hw : G.H w = G.terminal 1 (x.state 0)) :
    Tracks (frame A G) N a (fun i p => (heat^p) (v i)) x (G.terminal 1) := by
  refine ⟨Ratio.contract h hn,fun k => ?_⟩
  have ht := Tendsto.add hv (physical h hn hh ha hw k)
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [Ratio.end_lift A G (time_pos ha k),Ratio.lift A G ha,← transition_embed_pow]
  exact (dist_triangle _ _ _).trans
    (add_le_add (Positive.heat_le transition_bound _ _ _) le_rfl)

variable {u : Ultrafilter ι} {B : Frame P (u : Filter ι)} {χ : P.Charge} {Ω : P.E}

theorem legs (h : System B G N J b) (hn : Tendsto N (u : Filter ι) atTop)
    (hh : RegularHeat P) (ha : 0 < a) (t : Lattice u N a P χ)
    (hA : t.frame = frame B G a) (hΩ : Realizes t.frame (fun _ => origin) Ω)
    (hx : G.H (adjoint t.action Ω) = G.terminal 1 (x.state 0))
    (hy : G.H (t.action Ω) = G.terminal 1 (y.state 0)) :
    let c := (t.table hn ha).board
    First (frame B G) c c.signed (G.terminal 1 (x.state 3)) ∧
    First (frame B G) c (c.conjugate c.signed) (G.terminal 1 (y.state 3)) := by
  have hf := t.acts.back _ _ hΩ
  have hb := t.acts.forward _ _ hΩ
  rw [hA] at hf hb
  refine ⟨first_of_measurements ((t.table hn ha).forward_iff.mp ?_),
    first_of_measurements ((t.table hn ha).backward_iff.mp ?_)⟩
  · exact tracks h hn hh ha hf hx
  · exact tracks h hn hh ha hb hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model
end
