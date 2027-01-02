module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Union.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Aligned
import Mathlib.Tactic.Linarith

/-! Select the chart aperture and the dyadic time after the two
auxiliary pairs have been prescribed. No change occurs to either
principal radius or either pair of comparison disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly

open Set Metric Real Filter
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time

variable {k N n j : ℕ} {ε u t κ a : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V₁ : Filter Light.Index}
    {δ i o R : Bool → ℝ}

local notation "p₀" => Fan.radius u 1
local notation "q₀" => Fan.radius u 2
local notation "D₀" => planeNet G.net

variable [TopologicalSpace.SeparableSpace H]

theorem Resolution.choose (r : Resolution k Fence.span)
    (g : Lower.Source G τ V₁) (hd : Cell.Dilates G)
    (h : Fan.Height k N (1/16) u)
    (w : Union.Roots D₀ κ p₀ q₀ u δ i o R) :
    ∃ t a m, Dome.Chart D₀ k N p₀ q₀ u t (1/16) Fence.span i ∧
      Fence.Prepared k N p₀ q₀ u t κ a m := by
  obtain ⟨hu,_⟩ := r.size h
  obtain ⟨hs,h₁,h₂⟩ := Fan.radius_gap hu.1 hu.2
  have hk := r.positive
  have he := Dome.basis hs h₂ hk (show (1:ℝ)/16 ∈ Ioc (0:ℝ) (1/16) by
      exact ⟨by norm_num,le_rfl⟩) (by norm_num [Fence.span] : 0 < Fence.span)
    (by norm_num [Fence.span]) r.fit h
  have hi (b : Bool) : i b ∈ Ioc (0:ℝ) q₀ :=
    ⟨(w.pair b).cuts.pos,(w.pair b).cuts.lower.le.trans (Union.rad_mem hs b).2⟩
  obtain ⟨t,hg⟩ := Dome.choose g hd he hk le_rfl h hi
  have hl : Fence.Layout k N p₀ q₀ u t κ :=
    ⟨he,hk,(Fan.narrower hk N).trans r.small,by linarith only [h.high],
      by linarith only [h₁],hg.choice.index,(w.pair false).target.ratio⟩
  obtain ⟨a,m,ha⟩ := hl.choose
  exact ⟨t,a,m,hg,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
