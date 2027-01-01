module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ExtendSection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Synthesis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Strong

/-! A sector test for the printed graphs suffices to select uniformly bounded right inverses that lift invariant low inputs to invariant columns. -/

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

def mapAt (m b k : ℕ) :=
  (X.m.Q.comp (changePrice hs X.h hw)).comp (s.reading q r m j n b k).graph

def Stable (m b k : ℕ) :=
  ∀ y, Fixed X.F y → (mapAt X s q hs hw m b k y).val ∈ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed sp.system sp.orthogonal

theorem select
    (hsource : ∃ R : Z →L[ℝ] κ → ℝ, (∀ y, target X j (R y) = includeBand sp y) ∧
      ∀ y, Fixed X.F (R y))
    (hl : s.Leg q X.c) (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop)
    (hstable : ∀ᶠ i in l, Stable sp X s q hs hw (M i) (b i) (k i)) :
    ∃ C ≥ (1:ℝ), ∀ᶠ i in l,
      let y := s.reading q r (M i) j n (b i) (k i)
      ∃ T : L →L[ℝ] κ → ℝ, ‖T‖ ≤ C ∧ ‖y.graph.comp T‖ ≤ C ∧
        (∀ x, X.m.Q (changePrice hs X.h hw (y.graph (T x))) = x) ∧
        ∀ x : Z, Fixed X.F (T (includeBand sp x)) := by
  have := Selection.Letter.Packet.Field.Annulus.Symmetry.sector_finite sp.system sp.orthogonal p
  obtain ⟨R,hR,hf⟩ := hsource
  let f := fun i => mapAt X s q hs hw (M i) (b i) (k i)
  have h : ∀ᶠ i in l, Interior (f i) (reduceBand sp) (includeBand sp) R :=
    hstable.mono fun i hi y => Grade.Fixed.include_reduce sp (hi (R y) (hf y))
  obtain ⟨C,hC,hc⟩ := sections (onto X j) (Grade.Fixed.reduce_include sp) hR
    (strong_limit X s q hs hw hl hm hb hk) h
  obtain ⟨D,hD,hd⟩ := graph_bounded q M r j n (s.vector_limit q X.c hb hk hl j n)
  refine ⟨max C (D*C),hC.trans (le_max_left ..),?_⟩
  filter_upwards [hc,hd] with i hi he
  obtain ⟨T,hT,ht,hf'⟩ := hi
  intro y
  refine ⟨T,hT.trans (le_max_left ..),?_,ht,fun x => ?_⟩
  · exact (y.graph.opNorm_comp_le T).trans ((mul_le_mul he hT (norm_nonneg T)
      hD).trans (le_max_right ..))
  obtain ⟨z,hz⟩ := hf' x
  rw [hz]
  exact hf z

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
