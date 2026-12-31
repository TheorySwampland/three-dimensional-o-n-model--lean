module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Bridge.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiplication by the strip width gives the final small power.
Even after the pressure and source factors, the three contributions
to the reflected comparison each vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate

open Critical Critical.Interaction Filter Real Set NonGaussian MeasureTheory
open Interpolate (scale error penalty)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {m T s p q A D C σ f g : ι → ℝ}
    {a b c Δ κ K v : ℝ} {Q : FieldLaw 2}
    (hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ)
    (hm : Tendsto m l atTop)

def decay : ℝ := -(1/25)

theorem Order.local_band (h₁ : Order l m (Δ-99/100) A)
    (h₂ : Order l m (Δ-1-gain) D) (hp : Order l m Δ p)
    (hs : Order l m narrow s) (K : ℝ) :
    Order l m (Δ-2-9/200) (fun i => Mass.bandCost K (s i) (A i) (D i) (p i)) := by
  have h₀ := ((hs.left (3*K)).mul h₂.absolute).raise
    (show narrow+(Δ-1-gain) ≤ Δ-2-9/200 by unfold narrow gain; linarith only)
  refine (h₀.add ((((hs.pow 2).left (9*K)).mul h₁.absolute).left 2 |>.raise ?_)).add
    ((((hs.pow 3).left (54*K)).mul hp).raise ?_)
  all_goals norm_num [narrow]; linarith only

theorem Order.local_total (hT : Order l m (3-Δ) T)
    (hs : Order l m narrow s) (hE : Order l m (-12) C)
    (h₁ : Order l m (Δ-99/100) A) (h₂ : Order l m (Δ-1-gain) D) (hp : Order l m Δ p)
    (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (K : ℝ) :
    Order l m decay (fun i => Mass.backCost K (T i) (s i) (C i) (A i) (D i) (p i)) := by
  have hb := Order.local_band h₁ h₂ hp hs K
  have hh := ((hT.left 2).mul ((hE.left 2).left K)).right (4*π*2)
  have hi := ((hT.left 2).mul hb).mul ((hs.left 16).left (4*π))
  exact ((hh.raise (show 3-Δ+ -12 ≤ decay by unfold decay; linarith only [hΔ.1])).add
    (hi.raise (by unfold narrow decay; linarith only))).left _

include hm in
theorem total (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hT : Order l m (3-Δ) T)
    (hc : 0 < c) (ht : ∀ᶠ i in l, c*m i ^ (3-Δ) ≤ T i)
    (hC : Order l m (-20) C) (hp : Order l m Δ (fun i => Band.pressure hu (T i)))
    (hq : Order l m Δ (fun i => Band.pressure hu (2*T i)))
    (hB : Order l m Δ (fun i => Band.pressure hu (Collar.upper (3-Δ) κ (T i)))) (K : ℝ) :
    Order l m decay (fun i =>
      Bridge.price hu K κ (T i) (m i ^ narrow) (m i ^ resolution) (C i) (m i ^ step) (m i ^ reach)) := by
  have hs := radius hm narrow
  have hA := hT.odd (hs.left 2)
  have hD := hT.even (hs.left 2)
  have he := leak hu hm hΔ hT hC κ
  have hf := probe_loss hu hm hΔ hA hD hc ht hp hq
  have h₁ : Order l m (Δ-99/100) (fun i =>
      Collar.singleLoss hu κ (T i) (m i ^ narrow) (m i ^ resolution) (C i)) :=
    (he.raise (by linarith only [hΔ.1])).add (((hA.ratio hc ht).mul hq).raise (by linarith only))
  have h₂ : Order l m (Δ-1-gain) (fun i =>
      Collar.pairLoss hu κ (T i) (m i ^ narrow) (m i ^ resolution) (C i) (m i ^ step) (m i ^ reach)) :=
    ((he.left 2).raise (by unfold gain; linarith only [hΔ.1])).add hf
  have hb := hT.local_total hs he h₁ h₂ hB hΔ K
  have ha := ((((hT.left 2).mul (he.left K)).right (4*π*(2-0))).left (2*π)).raise
    (show 3-Δ+ -12 ≤ decay by unfold decay; linarith only [hΔ.1])
  have hw := ((const hm (9*K)).div_radius narrow).mul ((radius hm resolution).left 2)
  have hi := ((hB.mul ((hT.mul hw).right (32*π))).left (2*π)).raise
    (show Δ+(3-Δ+(0-narrow+resolution)) ≤ decay by unfold resolution narrow decay; linarith only)
  exact (((hi.left 2).add ha).left 2).add ((hi.left 4).add hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate
end
