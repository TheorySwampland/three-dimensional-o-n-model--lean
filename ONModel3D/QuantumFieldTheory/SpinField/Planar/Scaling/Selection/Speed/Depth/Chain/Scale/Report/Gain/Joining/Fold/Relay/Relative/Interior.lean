module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Contract the same report step on every interior transition using its two physical references. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open TreeJet (Kernel Model Measured Residual Menu Forward fare_reference)
open Network
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer)
open Relay.Layout (Plan wall)
open Real (exp)
open scoped Classical Topology

attribute [local instance] Panel.finite

variable {A I κ : Type} [Fintype A] [Fintype I] [Fintype κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ : ℕ} {p : Site} {R ρ τ b r : Spacing} {K : Channel (width m) A}
    {S : System (↥(Layout.domain m j) → A) κ}
    {U V : κ → Menu (↥(Layout.domain m j) → A)}
    {D : κ → κ → ℝ}
    {t : Fee κ} {χ δ θ A₀ C b₀ : ℝ}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {F : κ → Test (wall L B R r i)} {G : κ → Outer}
    (h : Plan m N j B n p R ρ τ b r) (hc : Meet.Mixing.Interior K)
    (P : Sensor A 0 L) (hi : i < n)

local notation "Y" => h.panel hc P
local notation "M" => wall L B R r i
local notation "z₀" => center 0 L p
local notation "E" => t.u.γ*(8*t.D+1)*t.u.cap

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem interior (hν : IsFreeBoundaryState betaChi t.ν) (hm : Measured P t.ν S.law)
    (hs : S.Measured i (Y (i+1)).kernel (Y i).kernel t.k t.r t.u.δ t.u.γ E
      t.η t.u.cap t.u.H (Y i).region (Y (i+1)).region (Cut.Lattice.gate e t.ν F G) U V)
    (hr : Residual S.law (Y (i+1)).kernel (Y i).kernel P z₀ M t.η)
    (he : Height.Effective e t.ν A₀ C b₀ B M F G)
    (ha : t.A₀ = A₀+1) (hC' : t.C₀ = C+1) (hC : 0 ≤ C)
    (hw : Slack κ t.u.M₀ A₀ C b₀ B t.q δ χ)
    (ht : t.u.H*(t.u.Z*t.η*t.u.cap) ≤ δ/2)
    (hh : Accuracy t.ν P z₀ F G U V (δ/2))
    (hf : ∀ z, ∀ a, Residual S.law (Y (i+1)).kernel ((U z).p a) P z₀ M t.η)
    (hj : 0 < i) :
    (stage h hc P hi hν hm hs hr).Contracts := by
  have hB : 1 ≤ B := Nat.one_le_cast (α := ℝ) |>.mp
    (by rw [← h.ratio]; linarith only [h.large])
  rw [Pass.Contracts,h.reference hc P hi.le,after h hc P hi.le]
  exact hh.contract hν hm he ha hC' hC hw ht hB
    (h.wall_pos L ((Nat.sub_le i 1).trans hi.le)) (h.previous_le L i)
    (h.housed hc P hi.le) (uses h hc P hi.le) hs.remote (h.remote hc P hi.le hj)
    hr hs.ring.positive hs.column hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
