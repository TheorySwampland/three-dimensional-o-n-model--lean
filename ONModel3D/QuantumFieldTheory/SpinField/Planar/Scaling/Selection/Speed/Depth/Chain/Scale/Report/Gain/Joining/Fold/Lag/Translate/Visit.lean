module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Constant
import Mathlib.Tactic.GCongr

/-! The original uncut insertion can be translated together with a bounded exterior to any prescribed exponential accuracy. Both truncations are removed against their own physical marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Translate

open Filter Finset PowerSeries WordJet Reference TreeJet
open Exchange.Lift (view Move)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S : Finset Site} {a : Site} {r η M H B : ℝ}
    {F G O P : (↥S → A) → Direction}
open Relay Relay.Truncate
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Recovery.Letter (Word)
open WordJet.Refine (triangle)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem translated (k : ℕ) (D H M : ℝ) (hD : 0 ≤ D) :
    ∃ d ≥ 2, ∀ᶠ j : ℕ in atTop,
      ∀ {s : ℕ} {n : ℤ} {x : X} {S : Finset Site} {B : ℝ} {a : Site} (O P : (↥S → A) → Direction)
      (hp : Baseline U s n) (_hc : Consistent U s n),
      Move U s n x S k B (exp (-(3+D+H+M)*j)) → ‖a‖ ≤ B → Tracks a O P →
      (∀ y, testNorm k 1 (O y) ≤ exp (H*j)) → (∀ y, testNorm k 1 (P y) ≤ exp (H*j)) →
      ∀ {q : Letters A} (V : Word A (j^2) → Direction)
        (h₀ : StatisticalMechanics.move 0 (box (j^2)) ⊆ S)
        (hz : StatisticalMechanics.move a (box (j^2)) ⊆ S),
      (∀ W y, 0 < entries q W y) → Homogeneous q →
      (∀ y, (table hp S x).base y = entries q S y) →
      (table hp S x).price (Kernel.reveal id) k 2 ≤ exp (D*j) →
      Potential.Posterior.Envelope q k (2*d) (exp (1/2*j)) V →
      let Q := table hp S x
      testNorm k 1 (Q.law (O * center Q (V ∘ crop h₀)) -
        Q.law (P * center Q (V ∘ crop hz))) ≤ exp (-M*j) := by
  obtain ⟨d,hd,h⟩ := Truncate.visit one_pos k D H (M+1)
  refine ⟨d,hd,?_⟩
  filter_upwards [h,absorb k D H M,absorb_three M]
    with j hj h₁ h₂ s n x S B a O P hp hc hm ha ho hO hP q V h₀ hz hpos hh hq hr hV
  intro Q
  have hx := hj Q V O hpos hh hq h₀ hr hV hO
  have hy := hj Q V P hpos hh hq hz hr hV hP
  rw [one_mul] at hx hy
  let W := Truncate.cut k (exp j) ∘ V
  have hq' : Q.price (Kernel.reveal id) k 2 ≤ exp (D*j)^2 :=
    hr.trans (le_self_pow₀ (Real.one_le_exp_iff.mpr (by positivity)) (by decide))
  have h₃ := centered (input h₀ hz W) ho hp hc hm ha (Real.exp_pos j) (Real.exp_pos (H*j))
    (Real.exp_pos _).le (fun _ => Truncate.cap (Real.exp_pos _).le _) (fun _ => Truncate.cap (Real.exp_pos _).le _)
    hO (Real.exp_pos _).le hq'
  rw [← neg_sub,map_neg_eq_map] at hy
  exact (triangle ..).trans ((add_le_add hx ((triangle ..).trans
    (add_le_add (h₃.trans (h₁ k le_rfl)) hy))).trans h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Translate
end
