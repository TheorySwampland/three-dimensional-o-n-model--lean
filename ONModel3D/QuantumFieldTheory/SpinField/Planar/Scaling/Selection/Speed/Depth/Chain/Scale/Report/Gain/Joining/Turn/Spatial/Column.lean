module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ExactColumn

/-! From a full-band right inverse construct one common magnetic column. Its price and clipped source transform together, so either probe uses the same stationary input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Acceleration.Menu (target onto)
open Acceleration (motion motion_read)
open Stress.Insertion.Radial (UnitRadius)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {u d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Calibration.High.Supply κ Q Δ p d u η)

open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Selection.Network.Eliminate (realize_turn)
open Mark.Group.Band (covariant_front)
open Mobius.Table (Outside)
open Coordinate (synth)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {a b C z : ℝ} {r β n : ℕ}
    {u₀ : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    (t : Grade.Template sp e u₀ y a b C β n c₀ d₀ z)
    (he : X.F.ends = t.book.ends)
include he

open Filter
open scoped Topology
open Acceleration.Menu
open Selection.Network.Flow.Slot (Room Mass scale)
open Selection.Letter.Period.Magnetic.Recovery (reprice)
open Selection.Letter.Period.Magnetic.Recovery.Full (Open)
open Calibration.Gap.Column (sharpen shorter open_slot)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [Fintype A] {σ r₀ : ℝ} {θ : Wide} {j i m : ℕ}
    {ε H : ℝ} {ω : Group3 →* Equiv.Perm A}
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Acceleration (level)
open Recovery.Letter.Restart.Symmetry (bits)

variable (s : Signal A X.F u Δ σ) (q : Room X.F u θ (X.F.ratio.val^3))
    (hs : Size X.F r₀ j i) (hw : η.val ≤ θ.val) {k : ℕ}
    (hr : ClearAt X.F r₀) (hf : ∀ z, Fits X.F u r₀ m j i (X.F.ends.inner z))
    (hV : Joining.Turn.Spins θ (s.vector j i 0 k))
include hr hf hV

theorem measured_map (hd : 3 ≤ d) : Commutes sp e (mapAt X s q hs hw m 0 k) := by
  intro g x
  change X.m.Q (changePrice hs X.h hw
    (Acceleration.Menu.graph q r₀ m j i (s.vector j i 0 k) (rotate sp e g x))) =
    turn g (X.m.Q (changePrice hs X.h hw
      (Acceleration.Menu.graph q r₀ m j i (s.vector j i 0 k) x)))
  rw [reprice_graph X.h q hs hw,reprice_graph X.h q hs hw]
  exact query_physical sp e X t he hd g _ _
    (Joining.Turn.graph_rotated _ sp e (front sp e X t he) hf hr (hV.weaken hw) g x)

set_option maxHeartbeats 2500000 in
theorem physical_column {C₀ D : ℝ} (hE : Intertwined sp e X) (hd : 3 ≤ d)
    (ht : Natural s ω) (hp : ∀ w, ‖(s.reading q r₀ m j i 0 k).probe w‖ ≤ D)
    (T : L →L[ℝ] κ → ℝ) (hT : ‖T‖ ≤ C₀)
    (hj : ‖(s.reading q r₀ m j i 0 k).graph.comp T‖ ≤ C₀)
    (h : ∀ x, mapAt X s q hs hw m 0 k (T x) = x)
    (hsym : ∀ g x, rotate sp e g (T x) = T (turn g x)) :
    ∃ z : Column X s q hw r₀ m j i 0 k C₀ (D*C₀),
      Joining.Turn.Equivariant sp X z ω ∧ Lifted sp X s q hw z := by
  let v := s.reading q r₀ m j i 0 k
  let J := (clip (r₀/2) r₀).comp (v.graph.comp T)
  let Y : Calibration.Gap.Menu A m (m-m/2) X.m.Q :=
    { J := (Acceleration.Menu.lower X.F r₀ (hs.allow X.h) hw).comp J
      probe := fun w => (v.probe w).comp T
      right := h
      inner := fun w b e => by rw [v.inside w b e] }
  have hfront := front sp e X t he
  have hfix (x : Z) : Fixed X.F (T (includeBand sp x)) :=
    fixed_coordinates sp e hfront fun g =>
      (hsym g _).trans (congrArg T (Subtype.ext (x.property.2 g)))
  refine ⟨⟨hs,hf,J,?_,Y,fun _ => rfl,fun w => ?_,fun f O hx z => ?_⟩,
    ⟨query_physical sp e X t he hd,front_section sp e X t he hE,?_,?_⟩,fun x => ⟨_,hfix x,rfl⟩⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg (v.graph.comp T))
        (norm_clip (F := X.F) (u := u) (v := r₀/2) (r := r₀))).trans hj)
  · exact ((v.probe w).opNorm_comp_le T).trans (mul_le_mul (hp w) hT (norm_nonneg T)
      ((norm_nonneg (v.probe w)).trans (hp w)))
  · exact s.witness q r₀ m j i 0 k f (O.comp (clip (r₀/2) r₀)) hx (T z)
  · intro g x
    have hv := Joining.Turn.graph_rotated (h := q) _ sp e hfront hf hr hV g (T x)
    rw [hsym] at hv
    exact Joining.Turn.cropped_pair q hs hf _ hv
  intro g w x
  change v.probe (Carrier.Spin.carryWord ω g m w) (T (turn g x)) = v.probe w (T x)
  rw [← hsym]
  exact moved_probe (j := j) (i := i) (b := 0) (k := k) sp e hfront ht hr g w (T x)

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
