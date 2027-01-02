module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Pass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Construct an actual report step, pricing its first passage without any separation from an earlier ring. -/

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

def stage (hν : IsFreeBoundaryState betaChi t.ν) (hm : Measured P t.ν S.law)
    (hs : S.Measured i (Y (i+1)).kernel (Y i).kernel t.k t.r t.u.δ t.u.γ E
      t.η t.u.cap t.u.H (Y i).region (Y (i+1)).region D U V)
    (hr : Residual S.law (Y (i+1)).kernel (Y i).kernel P z₀ M t.η) :
    Pass S t i (Y i) (Y (i+1)) := by
  have hn := h.wall_pos L ((Nat.sub_le i 1).trans hi.le)
  have hh := h.housed hc P hi.le
  refine ⟨D,U,V,hs,h.dominates hc P t.u.transport hi,?_,?_⟩
  · intro f
    rw [h.reference hc P hi.le]
    exact fare_reference _ _ hν hm _ hn t.u.forward hh _ f
  intro f l hf
  rw [h.reference hc P hi.le,after h hc P hi.le]
  exact hr.mass hn (h.previous_le L i) t.u.forward hh f
    (pow_nonneg (zero_le_one.trans t.scale) _) hf _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
