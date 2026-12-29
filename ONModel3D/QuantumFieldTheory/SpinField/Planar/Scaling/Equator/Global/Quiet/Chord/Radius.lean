module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Receipt.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.History
import Mathlib.Tactic.Linarith

/-! Both endpoint discrepancies reduce to an area integral on the
fixed chord, with the same constants for every shorter angular cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Filter MeasureTheory Loop.Probe

variable {p t N r b a u M C : ℝ} {S : Finset Sweep.Site → ℝ} {j : End}

private theorem root_position (hr : 0 ≤ r) {θ : ℝ} (hb : b < π) (ht : θ ∈ Icc 0 b) :
    -Shoulder.point r b (Shoulder.rise r θ) = Front.point r (-θ) := by
  rw [Shoulder.point_rise hr hb ht]
  apply Complex.ext
  · simp [Front.point,UniqueCFT.Geometry.asComplex,sin_neg]
  simp [Front.point,UniqueCFT.Geometry.asComplex,Shoulder.rise,cos_neg]
  ring

theorem bill_eq (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) {κ : ℝ} (hd : ArcLoop.Gap (κ*r+r) r)
    (hu : u ∈ Ioc 0 (π/2)) (hb : b < π) (ha : a ≤ b) (j : End) :
    bill S j u b a κ r = ∫ θ in Ioo 0 a, expense S j (κ*r) r u b θ := by
  unfold bill
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have h₀ : θ ∈ Icc 0 b := ⟨hθ.1.le,hθ.2.le.trans ha⟩
  have ht := trail_pressure hs hf he hd (Ioc_subset_Icc_self hu)
    (show θ ∈ Icc 0 π from ⟨h₀.1,h₀.2.trans hb.le⟩) j
  cases j <;> simp only [mixed,same,wings,expense,root_position hd.pos.le hb h₀] at ht ⊢ <;>
    rw [ht]

theorem bill_radial (hp : Small p) (hb : p ≤ 1/100000)
    (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hm : ExteriorMonotone S)
    (hN : 0 < N) (h : (panel hp hb hN j).price S ≤ C)
    (hu : u ∈ Ioc 0 (π/2)) (hv : 32*p ≤ u/10)
    (hb' : b < π) (hw : 32*p ≤ tan (b/2)^2/5)
    (ha : a ≤ p/200) (hab : a ≤ b) :
    (∫ r in Ioo (N*left p j) (N*right p j), r * bill S j u b a (ratio p j (r/N)) r) ≤
      C/(1-cos (p/200)) := by
  have hi := weighted_radial p j N (f := bill S j u b a)
    (bill_measurable S j u b a) (bill_bound hs j u b a)
  refine radial hp hb hN hs hm h (f := fun r => bill S j u b a (ratio p j (r/N)) r) hi ?_
  intro r hr
  have ht : r/N ∈ range p j := ⟨(le_div_iff₀' hN).mpr hr.1.le,(div_le_iff₀' hN).mpr hr.2.le⟩
  have hd := (chart_radius hp hN ht).2.2.1
  have hu' := expense_le hp hb hN ht hs he hm hu hv hw ha (trail_measurable ..)
  rw [mul_div_cancel₀ _ hN.ne'] at hd
  dsimp only at hu'
  rw [mul_div_cancel₀ _ hN.ne'] at hu'
  rw [bill_eq hs hf he hd hu hb' hab j]
  exact hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
