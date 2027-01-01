module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Germ

/-! Transfer a local comparison through the actual convergent
series, with the time-dependent isolated replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

open Network Network.Flow
open Acceleration.Bundle (Activity Sheet Pair view)
open Support (Space)
open Register (Packet output)
open scoped Classical

variable {κ L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : Frame κ} {u r H δ q ε : ℝ} {η : Wide}
    {m a N i j d : ℕ} {W W' : Set Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

open Cluster (Scheme Paid)
variable (g : Scheme F u r H δ m a) (hp : Paid F η a m H ε q)

variable (T : ℝ → Slot.Mass F u →L[ℝ] Slot.Mass F u)
    (hT : AnalyticAt ℝ (fun t => Bundle.duplicate F u r (T t)) 0)
    (hj : j < N/2)

local notation "A" => Activity F u r
local notation "M" => Bundle.duplicate F u r
local notation "S" => Bundle.Expansion.series (Turn.Draw.expansion g η hp)
local notation "step" => Multi.substitute S (fun t => M (T t))

include hT hj


theorem moving :
    ∀ᶠ z : ℝ × A × A in 𝓝 0, z.2 ∈ graph F u r q (cone m N (i+1) j) →
      (step z.1 z.2.1,step z.1 z.2.2) ∈ graph F u r q (cone m N i (j+1)) := by
  let e := Turn.Draw.expansion g η hp
  have ht : Tendsto (fun z : ℝ × A => ((0:ℝ),M (T z.1) z.2)) (𝓝 0) (𝓝 0) := by
    have hp₀ : ContinuousAt (fun z : ℝ × A => M (T z.1)) 0 :=
      hT.continuousAt.tendsto.comp (show Tendsto Prod.fst (𝓝 (0:ℝ × A)) (𝓝 (0:ℝ)) from
        continuousAt_fst.tendsto)
    have hm := hp₀.clm_apply (continuousAt_snd (p := (0:ℝ × A)))
    have hh : Tendsto (fun z : ℝ × A => M (T z.1) z.2) (𝓝 0) (𝓝 0) := by
      have hm₀ : Tendsto (fun z : ℝ × A => M (T z.1) z.2) (𝓝 0) (𝓝 (M (T 0) 0)) :=
        hm.tendsto
      rwa [map_zero] at hm₀
    exact tendsto_const_nhds.prodMk_nhds hh
  filter_upwards [represents e (ht.comp pair_left),represents e (ht.comp pair_right)]
    with z h₁ h₂ hx Y hn hy
  refine ((h₁ Y hn).trans ?_).trans (h₂ Y hn).symm
  exact tsum_congr (transfer_eq g hp hj hx (T z.1) hy)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
