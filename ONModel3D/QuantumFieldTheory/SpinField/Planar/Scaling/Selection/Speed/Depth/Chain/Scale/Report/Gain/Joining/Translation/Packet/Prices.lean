module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Production
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Recursive
import Mathlib.Tactic.Ring

/-! Bound each activated support by its fixed exponential price and one power of the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}

variable {w : Payments} {F : Record}

open Metric
open Reflect.Readout (Reads)
open Attach (Launch starts)
variable {f : Test A} {W : Finset Site} {s : ℝ}

variable {N : ℕ} {a : ℝ} {cost : Finset Site → ℝ}

variable {b q : ℂ → Reading} {L : History}

variable {σ η K : ℝ} {ω : ℕ → Finset Site → ℂ}

structure Prices (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ)
    (ω : ℕ → Finset Site → ℂ) (s C : ℝ) : Prop where
  positive : ∀ j X, ω j X ≠ 0
  budget : ∀ j, 1 ≤ j → j ≤ N → ∃ a K : ℝ, 0 ≤ K ∧
    Precision.Count.constant H * exp (2-a) ≤ 1/2 ∧
    (∀ X ∈ labels H U j, ‖ω j X‖ * s^(X.card-1) * exp (a*(X.card-1:ℕ)) ≤ K) ∧
    allowance m H * K ≤ C*(1/4)^j

theorem Prices.tariff {C : ℝ} (h : Prices m H U N ω s C)
    (hH : 0 ≤ H) (ht : t ∈ ball (0:ℂ) s) :
    Tariff m H U (N+1) (fixed ω) t (C*‖t‖) := by
  refine ⟨h.positive,?_⟩
  intro j hj hn
  obtain ⟨a,K,hK,ha,hw,hb⟩ := h.budget j hj (by omega)
  have hs : ‖t‖ ≤ s := (show ‖t‖ < s by simpa using ht).le
  refine ⟨a,K*‖t‖,mul_nonneg hK (norm_nonneg _),ha,?_,?_⟩
  · exact fun X hx => priced_weight hs (piece_connected hH hx).1 (hw X hx)
  rw [← mul_assoc,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
