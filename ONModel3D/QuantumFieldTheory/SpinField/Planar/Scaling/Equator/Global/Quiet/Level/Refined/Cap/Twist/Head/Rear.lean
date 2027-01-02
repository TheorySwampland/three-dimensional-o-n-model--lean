module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Reflection

/-! The reflected information limits and the ordinary relative entropy limits give stability of the rear quadratic form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Cap.Belt (Paid gaps)

open Passage (Stream)
variable {Y : ℕ → H} {J : Conjugation H}

variable [TopologicalSpace.SeparableSpace H]

theorem exterior (hm : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (p : ℂ) (hb : 0 < b) (he : b < r) (hΩ : ‖G.vacuum‖ = 1)
    (hv : Stream (W (ball p b)).commutant G.vacuum Y x C) :
    Tendsto (fun n => Form.exterior (W (ball p r)).commutant (W (ball p b)).commutant
        (Y n) G.vacuum)
      atTop (𝓝 (Form.exterior (W (ball p r)).commutant (W (ball p b)).commutant x G.vacuum)) := by
  have hi : Tendsto (fun n => mutualInfo (Y n) (W (ball p r)).commutant (W (ball p b)))
      atTop (𝓝 (mutualInfo x (W (ball p r)).commutant (W (ball p b)))) := by
    rw [Scalar.position hs] at hv
    rw [Scalar.position hs,Scalar.position hs]
    exact reflected_limit hm hc hr _ (mul_pos hs hb) (mul_lt_mul_of_pos_left he hs) hv
  have ht := anti ((hm.placed hs).planar.isotone (ball_subset_ball (x := p) he.le))
  have hh := ((hi.add (hv.relative hΩ ht)).add (hv.relative hΩ le_rfl)).sub
    (hv.relative hΩ (truncateRail_le _ (W (ball p r)).commutant))
  rw [Form.exterior,Read.Mix.value_unit hv.unit,VonNeumannAlgebra.commutant_commutant]
  exact hh.congr fun n => by
    rw [Form.exterior,Read.Mix.value_unit (hv.units n),VonNeumannAlgebra.commutant_commutant]

theorem rear (hm : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (p : ℂ) (hi : 0 < i) (hb : i < b) (ho : b < o) (hΩ : ‖G.vacuum‖ = 1)
    (hv : Stream (W (ball p i)).commutant G.vacuum Y x C) :
    Tendsto (fun n => Window.rear W (Y n) G.vacuum p b i o)
      atTop (𝓝 (Window.rear W x G.vacuum p b i o)) := by
  have ht := anti ((hm.placed hs).planar.isotone (ball_subset_ball (x := p) hb.le))
  have h₁ := exterior hm hc hr hs p (hi.trans hb) ho hΩ (hv.mono ht)
  have h₂ := exterior hm hc hr hs p hi hb hΩ hv
  have h₃ := exterior hm hc hr hs p hi (hb.trans ho) hΩ hv
  have h₄ := hv.relative hΩ
    (show W ∅ ≤ (W (ball p i)).commutant from (hm.placed hs).planar.locality (by simp))
  unfold Window.rear Window.head Cap.Local.rail
  exact (((((h₁.add h₂).sub h₃).sub ((hv.limit.norm.pow 2).mul_const _)).add h₄).div_const 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
