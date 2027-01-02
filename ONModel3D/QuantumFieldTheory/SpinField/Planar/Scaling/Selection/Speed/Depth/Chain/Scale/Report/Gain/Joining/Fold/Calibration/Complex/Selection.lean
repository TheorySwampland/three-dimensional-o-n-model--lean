module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Report

/-! Choose one analytic extension per displayed history and continue all the transfers with their shared values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset Filter Metric
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt inserted)
open Translation.Reversal.Normalize (punctured)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)
open scoped Classical Topology

variable {m j N : ℕ} {r u δ H C K s : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M W : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading} {L : Finset SlotIndex}
    {J : Finset SlotIndex → ℂ → ℂ} {y : ℝ → Finset SlotIndex → ℂ}
    {x : ℝ → Reading} {a : ℂ → Reading}

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem selected_exact {ℓ : Filter ℝ} [ℓ.NeBot] (hℓ : ℓ ≤ 𝓝[≠] 0)
    (g : Geometry m H r u δ) (hs : 0 < s)
    {P : Finset SlotIndex → ℂ → ℂ → Prop}
    (he : ∀ᶠ w : ℝ in ℓ, Exact m H U w N M₀ (x w) (y w))
    (hv : ∀ L, Prefix m H U N M₀ L → ∃ J : ℂ → ℂ,
      DifferentiableOn ℂ J (ball 0 s) ∧ (∀ᶠ w : ℝ in ℓ, J w = y w L) ∧
      ∀ t ∈ ball (0:ℂ) s, P L t (J t))
    (hb : ∀ T ∈ packets H (outside H (U 1) M₀),
      (∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ (fun w => a w T) z) ∧
      ∀ᶠ w : ℝ in ℓ, a w T = x w T) (ht : t ∈ ball (0:ℂ) s) :
    ∃ J, Exact m H U t N M₀ (a t) J ∧ ∀ L, Delivered m H U N M₀ L → P L t (J L) := by
  let J := fun L => if h : Prefix m H U N M₀ L then (hv L h).choose else fun _ => 0
  have hJ (L) (h : Prefix m H U N M₀ L) :
      DifferentiableOn ℂ (J L) (ball 0 s) ∧ (∀ᶠ w : ℝ in ℓ, J L w = y w L) ∧
      ∀ z ∈ ball (0:ℂ) s, P L z (J L z) := by
    rw [show J L = (hv L h).choose from dite_eq_left h]
    exact (hv L h).choose_spec
  exact ⟨_,continue_exact hℓ g hs he (J := J) (fun L h => ⟨(hJ L h).1,(hJ L h).2.1⟩) hb ht,
    fun L h => (hJ L ⟨N,le_rfl,h⟩).2.2 t ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
