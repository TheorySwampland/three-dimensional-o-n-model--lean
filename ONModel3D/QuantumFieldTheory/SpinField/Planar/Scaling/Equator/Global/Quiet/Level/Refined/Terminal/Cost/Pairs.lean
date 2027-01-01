module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Static.Hinge

/-! Apply the two price schedules and the polar disk bound at each sufficiently late source time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost

open Set Metric Real Biarc
open Latitude (belt widths)
open Refined.Cell (envelope Seam)
open Loop (patch)
open Loop.Ratio (radius)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Ledger (Bank balance amount)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {ξ : ℝ → H}
    {n : ℕ} {A h L l a b s C R θ κ u v t T D B γ q q' : ℝ} {p z y : ℂ} {f k : Frame}
    {F E U V W : Set ℂ} {e : Bool} {j : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

open Filter MeasureTheory
open scoped Topology
variable {D₁ D₂ t₁ t₂ K₁ K₂ r : ℝ}

variable [TopologicalSpace.SeparableSpace H]
    {τ : ℝ × ℝ → ℝ} {Y Z : ℝ × ℝ → Set ℂ} {I : ℝ → Set ℂ}

def Pairs (G : Ground H) (ξ : ℝ → H) :=
  ∀ᶠ T in atTop, ∀ τ, Cap.Select.Selected G (ξ T) τ → Double (Slice.entropy G (ξ T) τ) τ

theorem pairs {η : ℝ → ℝ} {Δ : ℝ}
    (hw : Wing.Ready G ξ η Δ) (hv : Wing.Static.Ready G)
    (hp : ∀ T : ℝ, 1 ≤ T → Corner.Polar G (ξ T))
    (hm : ∀ᶠ T in atTop, Witness.TableReady G (ξ T)) :
    Pairs G ξ := by
  obtain ⟨_,_,_,_,_,_,_,_,hs,_,he⟩ := hw
  obtain ⟨_,_,_,hl,hd,_,hz,hz'⟩ := hv
  obtain ⟨_,_,_,h₂⟩ := rates hz hz' hl hd
  filter_upwards [hm,he (1/2) (by norm_num),eventually_ge_atTop 1] with T hT ha hi τ ht
  obtain ⟨_,_,_,h₁⟩ := rates ha.1 ha.2 (hs.outer.1.trans_le hs.outer.2)
    (hs.small.1.trans_le hs.reserve)
  have p := hp T hi
  exact double hT ⟨p.vacuum,p.finite _ (by norm_num)⟩ h₁ h₂ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
