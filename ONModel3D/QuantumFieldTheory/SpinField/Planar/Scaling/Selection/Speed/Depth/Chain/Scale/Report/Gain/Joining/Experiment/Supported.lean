module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Stationary

/-! Choose all norm bounds before the stationary input. Only the inputs with invariant low readings need a section preserving the sector. -/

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

open Filter
open scoped Topology
open Acceleration.Menu
open Selection.Network.Flow.Slot (Room Mass)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] {σ r : ℝ} {θ : Wide} {j n : ℕ}
    (s : Signal A X.F u Δ σ) (q : Room X.F u θ (X.F.ratio.val^3))
    (hs : Size X.F r j n) (hw : η.val ≤ θ.val)

open Selection.Letter.Period.Magnetic.Report (Replacement)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {R : Replacement X.F u Δ σ}
  (hsource : ∃ U : sector sp.system sp.orthogonal p →L[ℝ] κ → ℝ, (∀ y, target X j (U y) = includeBand sp y) ∧
    ∀ y, Fixed X.F (U y))
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def Constrained (m k : ℕ) (C : ℝ) : Prop :=
  let y := s.reading q r m j n 0 k
  ∃ T : L →L[ℝ] κ → ℝ, ‖T‖ ≤ C ∧ ‖y.graph.comp T‖ ≤ C ∧
    (∀ x, mapAt X s q hs hw m 0 k (T x) = x) ∧
    ∀ x : Z, Fixed X.F (T (includeBand sp x))

include hsource in
theorem supported {M k : ℕ → ℕ}
    (hl : ∀ c, R.leg c R.base = X.F.ends.unit.val^(-Δ) • Slot.point θ (q.centerLeg X.c c))
    (hm : Tendsto (fun e => (width (M e):ℝ)) atTop atTop) (hk : Tendsto k atTop atTop)
    (mark : Fin 2 → A → ℝ) (ε H : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ᶠ e in atTop, ∀ (Y : A → Mass X.F u) (hY : Bounded R mark ε H Y),
      Stable sp X (Acceleration.Menu.constant (p := p) X hY) q hs hw (M e) 0 (k e) →
      Constrained sp X (Acceleration.Menu.constant (p := p) X hY) q hs hw (M e) (k e) C := by
  by_contra hb
  have bad (i : ℕ) : ∃ e ≥ i, ∃ (Y : A → Mass X.F u) (hY : Bounded R mark ε H Y),
      Stable sp X (Acceleration.Menu.constant (p := p) X hY) q hs hw (M e) 0 (k e) ∧
      ¬ Constrained sp X (Acceleration.Menu.constant (p := p) X hY) q hs hw (M e) (k e) ((i:ℝ)+1) := by
    by_contra h
    apply hb
    refine ⟨(i:ℝ)+1,le_add_of_nonneg_left (Nat.cast_nonneg _),?_⟩
    filter_upwards [eventually_ge_atTop i] with n hn Y hY ht
    by_contra hh
    exact h ⟨n,hn,Y,hY,ht,hh⟩
  choose g hg Y hY hpair using bad
  have ht : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
  let z := Acceleration.Menu.sequence X Y hY
  have hz : z.Leg q X.c := hl
  have hs' : ∀ᶠ i in atTop, Stable sp X z q hs hw (M (g i)) i (k (g i)) :=
    .of_forall fun i => (hpair i).1
  obtain ⟨C,hC,h⟩ := select sp X z q hs hw hsource hz (M := M ∘ g) (hm.comp ht)
    (tendsto_id (α := ℕ) (x := atTop)) (hk.comp ht) hs'
  obtain ⟨i,hi,hi'⟩ := (h.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C)).exists
  obtain ⟨T,hT,hG,hx,hf⟩ := hi
  have he := hi'.trans (le_add_of_nonneg_right zero_le_one)
  exact (hpair i).2 ⟨T,hT.trans he,hG.trans he,hx,hf⟩

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
