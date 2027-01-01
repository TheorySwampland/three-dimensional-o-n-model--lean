module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Selection

/-! The price of the strong column is unchanged by a signed permutation at every invariant low argument. Keep the graph and the column witnesses together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
set_option maxRecDepth 4096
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

open Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology
open Acceleration.Menu
open Selection.Network.Flow.Slot (Room Mass)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] {σ r : ℝ} {θ : Wide} {j n : ℕ}
    (s : Signal A X.F u Δ σ) (q : Room X.F u θ (X.F.ratio.val^3))
    (hs : Size X.F r j n) (hw : η.val ≤ θ.val)
    {I : Type} {l : Filter I} {M b k : I → ℕ}

open Carrier.Spin (carryWord)
variable {β : Group3 →* Equiv.Perm A}

def Exact {m i k : ℕ} {C D : ℝ} (z : Column X s q hw r m j n i k C D)
    (β : Group3 →* Equiv.Perm A) : Prop :=
  ∀ (g : Group3) (w : Word A m) (x : Z),
    z.Y.probe (carryWord β g m w) (includeBand sp x) = z.Y.probe w (includeBand sp x)

set_option maxHeartbeats 1600000 in
theorem from_section {m i k : ℕ} {C D : ℝ} (hr : ClearAt X.F r) (ht : Natural s β)
    (hfit : ∀ a, Fits X.F u r m j n (X.F.ends.inner a))
    (he : ∀ w, ‖(s.reading q r m j n i k).probe w‖ ≤ D)
    (T : L →L[ℝ] κ → ℝ) (ht' : ‖T‖ ≤ C)
    (hj : ‖(s.reading q r m j n i k).graph.comp T‖ ≤ C)
    (h : ∀ x, mapAt X s q hs hw m i k (T x) = x)
    (hfixed : ∀ x : Z, Fixed X.F (T (includeBand sp x))) :
    ∃ z : Column X s q hw r m j n i k C (D*C), Exact sp X s q hw z β := by
  let y := s.reading q r m j n i k
  let J := (clip (r/2) r).comp (y.graph.comp T)
  let Y : Calibration.Gap.Menu A m (m-m/2) X.m.Q :=
    { J := (Acceleration.Menu.lower X.F r (hs.allow X.h) hw).comp J
      probe := fun w => (y.probe w).comp T
      right := h
      inner := fun w v e => by rw [y.inside w v e] }
  have hs' (g : Group3) (w : Word A m) (x : Z) :
      Y.probe (carryWord β g m w) (includeBand sp x) = Y.probe w (includeBand sp x) := by
    exact rotated (j := j) (n := n) (b := i) (k := k) ht g hr (hfixed x) w
  refine ⟨⟨hs,hfit,J,?_,Y,fun _ => rfl,fun w => ?_,fun f O hx z => ?_⟩,hs'⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg (y.graph.comp T)) (norm_clip (F := X.F) (u := u) (v := r/2) (r := r))).trans hj)
  · exact ((y.probe w).opNorm_comp_le T).trans (mul_le_mul (he w) ht' (norm_nonneg T)
      ((norm_nonneg (y.probe w)).trans (he w)))
  · exact s.witness q r m j n i k f (O.comp (clip (r/2) r)) hx (T z)


set_option maxHeartbeats 1600000 in
theorem selected (hr : ClearAt X.F r) (ht : Natural s β)
    (hsource : ∃ R : Z →L[ℝ] κ → ℝ, (∀ y, target X j (R y) = includeBand sp y) ∧
      ∀ y, Fixed X.F (R y))
    (hl : s.Leg q X.c) (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop)
    (hstable : ∀ᶠ i in l, Stable sp X s q hs hw (M i) (b i) (k i)) :
    ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ i in l,
      ∃ z : Column X s q hw r (M i) j n (b i) (k i) C (D (k i)), Exact sp X s q hw z β := by
  obtain ⟨C,hC,hc⟩ := select sp X s q hs hw hsource hl hm hb hk hstable
  obtain ⟨D,hd⟩ := s.probe_bound q r j n
  have hf := eventually_all.mpr fun a => hs.fits X.h.lower X.h.upper hm
    (X.h.fit.inner a) (X.h.fit.low a)
  refine ⟨C,hC,fun k => D k*C,?_⟩
  filter_upwards [hc,hb.eventually hd,hf] with i hi he hfit
  obtain ⟨T,ht',hj,h,hfixed⟩ := hi
  exact from_section sp X s q hs hw hr ht hfit (he (M i) (k i)) T ht' hj h hfixed

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
