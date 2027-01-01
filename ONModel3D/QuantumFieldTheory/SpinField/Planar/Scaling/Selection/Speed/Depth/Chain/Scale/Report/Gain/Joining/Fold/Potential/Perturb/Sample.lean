module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Recover
import Mathlib.Tactic.Positivity

/-! At every positive dilation, the two shifted series have the same detector and the same interior comparison prices. -/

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

local notation "X₀" => potential p j p.Y
local notation "X₁" => potential p j V
local notation "F₀" => functional p j p.F
local notation "F₁" => functional p j T
local notation "S₀" => fun s : Time => S (j (Prod.fst s))
local notation "Y₀" => fun s : Time => y (Prod.fst s)

variable {B : ℝ}

include b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1750000 in
theorem sampled (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (hξ : ‖ξ‖ ≤ 1)
    (hk : 4 ≤ k) (hn : k+4 ≤ n) (hJ : n+1 ≤ J*2) (hB : 0 < B) :
    Pick.Accurate (slice l y B) Y₀ (homogeneous p j) S₀ k
      (fun s => Pick.difference (X₀ s) (X₁ s) (x s.1) ξ n J (y s.1))
      (fun s => Pick.difference (F₀ s) (F₁ s) (x s.1) ξ n J (y s.1)) := by
  obtain ⟨i,hi,h⟩ := matched p b hj hy hr hx hξ hk hn hJ
  have h₀ := placed p hj hy hr (hx.mono fun _ h => h.trans (by norm_num))
  have h₁ := placed p hj hy hr (displace hy (by omega : 0 < J) hx hξ)
  have he := field_read (N := n) p b h₀ h₁ B
  obtain ⟨⟨a,ha⟩,h⟩ := h B hB
  refine ⟨⟨i,hi,a,ha⟩,fun K hK => ?_⟩
  obtain ⟨d,hd,e,he',u,hu⟩ := h K hK
  refine ⟨d,hd,e,he',u,?_⟩
  filter_upwards [he,hu] with s he hu
  rwa [he]

theorem node (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (hξ : ‖ξ‖ ≤ 1)
    (hk : 4 ≤ k) (hn : k+4 ≤ n) (hJ : n+1 ≤ J*2) (hB : 0 < B)
    (c : ℕ) (hc : 0 < c) :
    Pick.Price (slice l y B) Y₀ (homogeneous p j) S₀ k
      (fun s => Pick.difference (X₀ s) (X₁ s) (x s.1) ξ n J (c*y s.1))
      (fun s => Pick.difference (F₀ s) (F₁ s) (x s.1) ξ n J (c*y s.1)) := by
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have h := sampled p b hj (Pick.positive hy hc') ((Pick.smaller hy hc').trans_isLittleO hr)
    hx hξ hk hn hJ (show 0 < 2*B by positivity)
  exact (h.restrict (Pick.interior hy hc' hB)).node (Residual.scale_slice hy B) hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
