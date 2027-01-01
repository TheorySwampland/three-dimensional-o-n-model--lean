module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Compare.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the signed column perturbation with the displaced genuine solution on one moving panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

variable [l.NeBot] [CompleteSpace X] {n k J M : ℕ} {x : ℕ → X} {ξ : X}
    {V : Fields X p.q} {T : Laws A X S}
    (b : Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous D p.W.sites
      p.geometry.floor ξ p.Y p.F V T)

def displaced (x : ℕ → X) (ξ : X) (y : ℕ → ℝ) (J : ℕ) (s : ℕ) := x s + y s^J • ξ

omit [l.NeBot] [CompleteSpace X] in
theorem displace (hy : PositiveScale l y) (hJ : 0 < J)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (hξ : ‖ξ‖ ≤ 1) :
    ∀ᶠ s in l, ‖displaced x ξ y J s‖ ≤ 1 := by
  filter_upwards [hy.pos,hx,hy.zero.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)]
    with s hp hx hy
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (pow_pos hp _).le]
  exact (add_le_add hx (mul_le_of_le_one_right (pow_pos hp _).le hξ)).trans
    ((add_le_add le_rfl ((pow_le_pow_of_le_one hp.le (by linarith only [hy]) hJ).trans
      ((pow_one _).trans_le hy))).trans (by norm_num))

include b in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem matched (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (hξ : ‖ξ‖ ≤ 1)
    (hk : 4 ≤ k) (hn : k+4 ≤ n) (hJ : n+1 ≤ J*2) :
    ∃ i : ℕ, Stream.Match l y (homogeneous p j) (S ∘ j)
      (Placement.field hκ p.lower p.Y p.R j y (displaced x ξ y J) n)
      (field hκ p.lower p.Y V p.R j y x n J)
      (Placement.row p.F p.R j y (displaced x ξ y J) n)
      (row p.F T p.R j y x n J) k i := by
  have h₀ := placed p hj hy hr (hx.mono fun _ h => h.trans (by norm_num))
  have h₁ := placed p hj hy hr (displace hy (by omega : 0 < J) hx hξ)
  have h₂ := (Overlap.Neighbor.attach h₁ p.series p.physical p.steps
    (lower p j) (homogeneous p j) (by omega : 0 < n)).1
  have h₃ := trial h₀ p.series b p.state (p.admits.separation p.state)
    p.physical p.steps (lower p j) (homogeneous p j) (by omega : 0 < n) hJ
  have hs := route p (Actual.Bridge.lower p.geometry (le_max_left ..)) hj hy hr
  exact Compare.iteration p.W hs (p.axis.lower _ p.axis.fixed) p.away p.positive
    (hs₀ := fun s => p.geometry.floor (j s)) (setting p hj hy hr) (Overlap.uniform p.state p.admits)
    h₂ h₃ ((anchor h₀ p.series b (by omega : 0 < n) J).mono fun _ h => h.symm) hk hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
