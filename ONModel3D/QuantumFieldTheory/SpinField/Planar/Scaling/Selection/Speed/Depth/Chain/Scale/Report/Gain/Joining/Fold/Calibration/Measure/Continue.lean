module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Certified

/-! Continue the real transfers from an unstripped marked table to each complex parameter while retaining its actual degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Shield.Final.Fair (degree payment)
open Shield.Final.Direct (Exact Delivered physical_bill)
open Attach (starts)
open Normalize (strip)
variable {D C₀ : ℝ} {G₀ : ℂ → Finset Site → ℂ} {α₀ : ℝ → ℂ}

open Shield.Final.Fair (SlotIndex)
open Shield.Final.Direct (Prefix selected_exact start_support)
variable {M₀ : Finset Site} {X : Finset Site} {f₀ : ℝ → Finset Site → ℂ}
    {y₀ : ℝ → Finset SlotIndex → ℂ}

theorem strip_restores (hs : 0 < s) (ha : ∀ z ∈ ball (0:ℂ) s, Local z M L)
    (ho : ∀ X ⊆ M, ∃ C : ℝ, ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖L x X‖ ≤ C * ‖x‖^X.card) (t : ℂ) :
    Restores M t L (strip L t) := by
  intro X hx
  obtain ⟨C,hC⟩ := ho X hx
  exact congrFun (Normalize.unweight_eq (ha 0 (mem_ball_self hs) X hx) hC) t

theorem continue_marked {b : Filter ℝ} [b.NeBot] (hb : b ≤ 𝓝[≠] 0)
    (geo : Geometry m H r u δ) (hs : 0 < s) (hw : W ⊆ U 1)
    (ha : ∀ z ∈ ball (0:ℂ) s, Local z (U 1) L)
    (ho : ∀ X ⊆ U 1, ∃ C : ℝ, ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖L x X‖ ≤ C * ‖x‖^X.card)
    (hx : ∀ᶠ w : ℝ in b, Restores (U 1) w L (f₀ w))
    (he : ∀ᶠ w : ℝ in b, Exact m H U w N M₀ (inserted (f₀ w) W) (y₀ w))
    {P : Finset SlotIndex → ℂ → ℂ → Prop}
    (hv : ∀ V, Prefix m H U N M₀ V → ∃ J : ℂ → ℂ,
      DifferentiableOn ℂ J (ball 0 s) ∧ (∀ᶠ w : ℝ in b, J w = y₀ w V) ∧
      ∀ z ∈ ball (0:ℂ) s, P V z (J z)) (ht : t ∈ ball (0:ℂ) s) :
    ∃ J, Exact m H U t N M₀ (inserted (strip L t) W) J ∧
      ∀ V, Delivered m H U N M₀ V → P V t (J V) := by
  refine selected_exact (a := fun z => inserted (strip L z) W)
    (x := fun w => inserted (f₀ w) W) hb geo hs he hv ?_ ht
  intro T hT
  have hX := start_support hw hT
  let Y := W ∪ Acceleration.Register.support T
  refine ⟨fun z hz => Normalize.unweight_analytic (ha z hz Y hX) Y.card,?_⟩
  filter_upwards [hx,hb self_mem_nhdsWithin] with w h₁ h₂
  have hn := Complex.ofReal_ne_zero.mpr (show w ≠ 0 from h₂)
  apply mul_left_cancel₀ (pow_ne_zero Y.card hn)
  exact ((strip_restores hs ha ho w) Y hX).symm.trans (h₁ Y hX)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
