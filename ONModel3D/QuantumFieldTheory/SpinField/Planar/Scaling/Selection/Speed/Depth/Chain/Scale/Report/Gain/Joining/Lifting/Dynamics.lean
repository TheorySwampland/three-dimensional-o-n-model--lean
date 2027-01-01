module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Match
import Mathlib.Tactic.Positivity

/-! Identify the one-step measurement at the physical center.
The existing observation of a predicted regular potential gives
every scalar component of the increasing-box limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice

open Filter Finset MeasureTheory Reference Carrier
open Critical NonGaussian
open Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open LocalTest (regular)
open Carrier.Spin.Signal (SeriesBounds Observes symmetricSubspace advance_symmetric series_symmetric)
open scoped Classical Topology

variable {A F : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {w : space Q Δ}

variable [FiniteDimensional ℝ F] {a k N : ℕ} {B C c e : ℝ}
    {f : Frame (base v) F} {u : f.Coordinates a N C}

def Intertwines (h : Match u) : Prop :=
  ∀ {d : ℝ} (hd : d ≤ 3) {w : space Q Δ} (hw : w ∈ fixedEigen v.system v.orthogonal d)
    (o : Observation v d w) (z : F),
    h.probe hd hw o (f.shift z) = Observation.factor m d * h.probe hd hw o z

omit [FiniteDimensional ℝ F] in
theorem Match.unique (h : Match u) (x y : F)
    (he : ∀ {d : ℝ} (hd : d ≤ 3) {w : space Q Δ} (hw : w ∈ fixedEigen v.system v.orthogonal d)
      (o : Observation v d w), h.probe hd hw o x = h.probe hd hw o y) : x = y := by
  by_contra hn
  have hz := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hu : ‖‖x-y‖⁻¹ • (x-y)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hz.ne']
  obtain ⟨d,hd,w,hw,o,ho⟩ := h.separates _ hu
  apply ho
  rw [map_smul,map_sub,he hd hw o,sub_self,smul_zero]

theorem Match.updates (h : Match u) (hs : Intertwines h)
    (hC : 0 ≤ C) (hc : 0 < c) (hk : 2 ≤ k) (hb : f.Crude k c B e)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) : u.Updates := by
  intro z
  obtain ⟨y,hy⟩ := Frame.sample_limit u hC hc hk hb z
  have he : y = f.shift z := by
    refine h.unique _ _ ?_
    intro d hd w hw o
    have hl := Selection.Letter.Packet.Field.Low.lowest (v := v) hν hS hp hQ hd hw
    have hm := h.measure hd hw o (u.admitted z).step ((h.seed hd hw o z).step hl)
    rw [hs hd hw o z]
    exact tendsto_nhds_unique (((h.probe hd hw o).continuous.tendsto y).comp hy) hm
  rw [he] at hy
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice
end
