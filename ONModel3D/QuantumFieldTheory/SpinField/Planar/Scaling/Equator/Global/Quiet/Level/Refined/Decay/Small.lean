module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Decay.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Symmetry turns the two-sign bound into the signed charge
needed on each individual cut. The transformation acts on every
window of the placed net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Decay

open Real Filter
open scoped Topology

variable {s q a C A B : ℝ} {n : ℕ}

open Set Metric
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra
open Quarter (Square Even)
open Piece (amount)
open Section (charge)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x y Ω : H} {N S T : Set ℂ} {p : ℂ} {R : ℝ}

structure Flip (M : Set ℂ → VonNeumannAlgebra H) (Ω x y : H) : Prop where
  exists_motion : ∃ U : Motion H, U Ω = Ω ∧ U x = y ∧ ∀ E, conjugate U (M E) = M E

theorem Flip.charge (h : Flip M Ω x y) (hx : ‖x‖ = 1) (N S T : Set ℂ) :
    Section.charge M y Ω N S T = Section.charge M x Ω N S T := by
  obtain ⟨U,hΩ,rfl,hU⟩ := h.exists_motion
  have he (E : Set ℂ) : Corner.Mix.reading (M E) (U x) Ω = Corner.Mix.reading (M E) x Ω := by
    rw [Corner.Mix.reading_unit ((U.norm_map _).trans hx),Corner.Mix.reading_unit hx]
    simpa only [hU,hΩ] using Corner.Shape.cost_conjugate U (M E) x Ω
  have hh : chargeAt (U x) (M N) (M (N ∪ T)) (M S) = chargeAt x (M N) (M (N ∪ T)) (M S) := by
    simpa only [hU] using chargeAt_conjugate U hx (M N) (M (N ∪ T)) (M S)
  simp only [Section.charge,hh,he]

def Local (M : Set ℂ → VonNeumannAlgebra H) (Ω x y : H) (p : ℂ) (C B q s : ℝ) : Prop :=
  let D := M (ball p (100*s))
  Square D Ω x C ∧ Square D Ω y C ∧ Even D Ω x y (B*s^q)

variable [TopologicalSpace.SeparableSpace H]

theorem bound (w : Seamless M) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : Flip M Ω x y) (v : Local M Ω x y p C B q s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : 0 < s)
    (hk : 62 ≤ level s) (hc : C ≤ level s) (he : B*s^q+4*exp (-level s) ≤ 1)
    (hu : ∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s)
    (g : Blend.Growth (M (ball p (100*s))) Ω (M N) (M T) (M S) (amount A s) 30)
    (u : Dyadic.Small n s R N S T) :
    |charge M x Ω N S T| ≤ Transfer.error (amount A s + 8) 31 (level s) (B*s^q) := by
  obtain ⟨a,hi,h₁⟩ := Piece.relation w u hu hs hx hΩ
  have h₂ := (Piece.relation w u hu hs hy hΩ).2.2
  obtain ⟨q₁,q₂,hv⟩ := v
  have hh := Transfer.even g a hi q₁ q₂ hv hΩ hx hy (by unfold amount; positivity)
    hC (by linarith only [hk]) hc (by norm_num; exact hk) (by positivity) he
  rw [h.charge hx] at h₂
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh,h₁,h₂,show 0 ≤ Transfer.error (amount A s + 8) (30+1) (level s) (B*s^q) from (neg_le_self_iff.mp (hh.1.trans hh.2))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Decay
