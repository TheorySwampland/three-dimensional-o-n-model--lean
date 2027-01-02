module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Assess

/-! The price assumption is a joint estimate on actual sampled diagrams, with every free letter kept in the same test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Support (Space Fiber)
open Initial (Tested)
open scoped Classical

variable {κ ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {F : Frame κ} {u r H δ : ℝ} {m n : ℕ} {B : Finset Site}
    {g : Cluster.Scheme F u r H δ m n} {η : Wide}
    {D : ι → Route} {G : Finset ι}
    {ξ : Ω → Input F u (r*(1/2+δ)) r D} {k : Ω → ℝ}
    {Q : Space F (r*(1/2+δ)) r B →L[ℝ] ℝ}
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}
    {c : ℝ}

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000

def Majorant (η : Wide) (D : ι → Route) (G : Finset ι)
    (ξ : Ω → Input F u (v₀) r D) (k : Ω → ℝ)
    (Q : Space F (v₀) r B →L[ℝ] ℝ)
    (a : Input F u (v₀) r D → Space F (v₀) r B) (c : ℝ) :=
  ∀ z : Sample F u (v₀) r D, |∑ i, k i * Q (a (put Gᶜ (insertions η z) (ξ i)))| ≤
    c * ∏ i ∈ Gᶜ, charge η (D i) (z i)

theorem with_free (x y : Input F u (v₀) r D) (he : ∀ i ∉ G, x i = y i) :
    put Gᶜ y x = x := by
  funext i
  by_cases h : i ∈ G
  · simp [put,Action.reset,h]
  simp [put,Action.reset,h,he i h]

theorem Majorant.bound (hm : Majorant η D G ξ k Q a c)
    (ha : Realized g η D a) (hq : Tested Q) (hc : 0 ≤ c)
    (y : Input F u (v₀) r D) (he : ∀ i ∉ G, ∀ j, ξ j i = y i) :
    |∑ j, k j * Q (a (ξ j))| ≤ c * ∏ i ∈ Gᶜ, ‖y i‖ := by
  have hp (j : Ω) := with_free (ξ j) y (G := G) fun i hi => he i hi j
  simpa only [hp] using ha.assess Gᶜ k ξ hq hc hm y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal
end
