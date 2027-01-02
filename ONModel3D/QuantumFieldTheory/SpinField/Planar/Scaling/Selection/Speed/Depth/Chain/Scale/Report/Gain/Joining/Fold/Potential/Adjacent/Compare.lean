module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Result

/-! Recover the full directional fields in adjacent physical windows for the very same detector signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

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
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open Actual.Overlap (Trial)
open Actual.Overlap.Neighbor (index panel reset turn)
open Actual.Overlap

variable {n k : ℕ} {x : ℕ → X}
local notation "q₁" => index Z j
local notation "q₂" => index Z (Neighbor.next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (Neighbor.next j s)))
local notation "σ₀" => scan p j x y n
local notation "H₁" => Placement.field hκ p.lower p.Y p.R j y (turn y x) n ∘ after
local notation "H₂" => Placement.field hκ p.lower p.Y p.R (Neighbor.next j) y (reset y σ₀) n

open Actual.Residual (scale_slice time_limit next_slice)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Perturb.Pick (evaluate)

variable {τ : ℝ} {ξ : X}
local notation "P₁" => read p j p.Y after q₂
local notation "P₂" => read p (Neighbor.next j) p.Y id q₂
local notation "hh₂" => (fun s : Time => (p.hh _ : Homogeneous (q₂ s)))
local notation "y₀" => (fun s : Time => y (Prod.fst s))

open scoped RealInnerProductSpace
variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)

open Exact (Local Normal Paired Evolves)
local notation "hz₁" => (fun s : Time => (p.hz _ : Lower (q₁ s) κ))
local notation "hz₂" => (fun s : Time => (p.hz _ : Lower (q₂ s) κ))
local notation "hh₁" => (fun s : Time => (p.hh _ : Homogeneous (q₁ s)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem compare [l.NeBot] (hp : p.Certified) (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Overlap.Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (i : I) (hn : k+20 ≤ n) :
    Local l y q₂ k
      (first p d j x y n i - blend (coefficient p j x (B i) y n B) (second p d j x y n)) := by
  let : Nonempty I := ⟨i⟩
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have hξ := (B.orthonormal.norm_eq_one i).le
  have hu := hx.mono fun _ h => h.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have h₁ := Neighbor.position p.geometry hj hy hr (Neighbor.turn_small hy hu)
  have h₂ := Neighbor.position p.geometry hj' hy hr' (scan_unit p hj hy hpush hu n)
  have hi := Neighbor.index_step Z j
  have hH := (local_shift hy hi
    (placed h₁ (fun a => (p.series.stage a).tame p.series.built) n)).lower hy (by decide : 6 ≤ 7)
  have hW := (placed h₂ (fun a => (p.series.stage a).tame p.series.built) n).lower hy
    (by decide : 6 ≤ 7)
  have hU := (local_shift hy hi (placed h₁ (d.solved i).tame n)).lower hy (by decide : 6 ≤ 7)
  have hV (b : I) := placed h₂ (d.solved b).tame n
  have hc (b : I) := coefficients p B.toBasis hj hy hpush hx hξ n b
  have hS := Neighbor.setting p.geometry p.hh
    (p.compare (Chain.Scale.Report.Gain.Carrier.Balance.Phase.schedule 0)) hj hj' hy hr hr'
  have hR := Neighbor.route hp.2 p.hz p.hh hj hj' (Exact.positive_square hy)
    ((Exact.short hy).trans_isLittleO hr) ((Exact.short hy).trans_isLittleO hr')
  obtain ⟨_,_,h₀⟩ := ordinary p hj hj' hy hr hr' hpush hu (by omega : 4 ≤ k+6) (by omega : k+6+4 ≤ n)
  have hP : Paired l y hh₂ (k+6) H₁ H₂ := fun M hM τ hτ => (h₀ τ hτ).2 M hM
  have hf := forward_error h₁ p.series (d.solved i) p.physical p.shield p.steps hz₁ hh₁
    (by omega : k+6 < n)
  have hg (b : I) := forward_error h₂ p.series (d.solved b) p.physical p.shield p.steps hz₂ hh₂
    (by omega : k+6+1 < n)
  exact Exact.comparison (hq := hz₂) p.state hp.1 p.W hR hS (Overlap.uniform p.state p.admits).stable
    p.physical p.shield (p.axis.lower _ p.axis.fixed) p.away p.positive
    (Neighbor.floor p.geometry.floor j) hH hW hU (blend_local hy hc hV)
    (normal_shift hy hi (canonical h₁ (d.solved i) hz₁ n))
    (blend_normal hV (fun b => canonical h₂ (d.solved b) hz₂ n) _)
    (evolution_shift hy hi hf) (blend_evolves hS p.shield hW hV hc hg)
    hP (pair p d hj hj' hy hr hr' hpush hx i (by omega) hV) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
