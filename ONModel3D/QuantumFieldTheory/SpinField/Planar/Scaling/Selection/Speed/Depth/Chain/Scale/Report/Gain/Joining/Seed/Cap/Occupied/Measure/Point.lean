module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Probe.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift

/-! Specialize the single-cell law to the common linear probe of a retained pair. Repricing preserves every raw atom, so the two tests use exactly their native incoming and outgoing prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Terminal (Same)
open Spherical.Projection
open Spherical.Projection.Registration (Model)
open Spherical.Pressure
open Spherical.Pressure.Convolution (project lift reprice_pull lift_raw_eq)
open Spherical.Atlas (Cell)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s q : ℝ}
    {φ : Convolution.Space M s →ₗ[ℝ] ℝ}

theorem test_lift (hφ : Tested fun x => φ (project M s x)) (hq : 0 < q) :
    Tested fun x => φ (lift M hq s x) := by
  obtain ⟨T,hT⟩ := hφ
  obtain ⟨R,hR⟩ := reprice_pull M hq s T
  exact ⟨R,fun x => (hT _).trans (hR x)⟩

variable [Fintype κ] {b n : ℕ} {i : Cell (n*b)}
    {o : F.Tables} {l : Grade.Gain F o} {book : Book κ} {η : Wide}
    {C A Δ : ℝ} {p : Grade.Raw l book η C A Δ} {y z : N Graph}
    {w : Atlas.Space} {Z : Mark.Space ℝ →ₗ[ℝ] ℝ}

def Matches (M : Model F) (p : Grade.Raw l book η C A Δ) (i : Cell (n*b))
    (y z : N Graph) : Prop :=
  ∀ {w : Atlas.Space} {Z : Mark.Space ℝ →ₗ[ℝ] ℝ} {L T : Table.Map Graph}, ‖w‖ = 1 →
    M.radius*((1/(n:ℝ))/2) ≤ dist i.center (-w) →
    (∀ x u, Same p.L x u → Z x = Z u) → Unroll.Probe.Reads M p i w Z L T →
    N.eval _ y L = N.eval _ z T

set_option maxHeartbeats 650000 in
theorem Matches.test (h : Matches M p i y z) (hn : 0 < n) (hb : 4 ≤ b)
    (hs : 0 < 1/((n*b:ℕ):ℝ)) (ht : 0 < 1/(n:ℝ))
    (hw : ‖w‖ = 1) (hd : M.radius*((1/(n:ℝ))/2) ≤ dist i.center (-w))
    (hφ : Tested fun x => φ (project M s x))
    (hZ : ∀ x u, Same p.L x u → Z x = Z u)
    (he : ∀ g, Grid.Reading.near M n {i} g →
      φ (project M s (M.raw s g)) = Z (g.state w book p.L p.D F)) :
    φ (lift M hs s y) = φ (lift M ht s z) := by
  obtain ⟨L,hL⟩ := test_lift hφ hs
  obtain ⟨T,hT⟩ := test_lift hφ ht
  change ∀ w, φ (lift M hs s w) = N.eval _ w L at hL
  change ∀ w, φ (lift M ht s w) = N.eval _ w T at hT
  rw [hL,hT]
  refine h hw hd hZ ⟨?_,?_⟩
  · intro g hg
    rw [← hL,lift_raw_eq]
    exact he g (Grid.Reading.tighter hn hb hg)
  intro g hg
  rw [← hT,lift_raw_eq]
  exact he g (Grid.Reading.tight hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure
end
