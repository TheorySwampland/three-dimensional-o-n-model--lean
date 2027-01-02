module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Probability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Obtain the fourth moment of the original exterior report without clipping the individual legs, for every subset of retained observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement

open Finset WordJet TreeJet Critical Reference Real Filter
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {S : Finset Site}
    {q : Letters A} {s j k : ℕ} {p : List Signal.Mark}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
    {B H ε M σ : ℝ} {x : X} {z : Site}


theorem amplitude (hB : 1 ≤ B) {n : ℕ} (hn : n ≤ j) (ε : ℝ) :
    Still.charge B ε j n ≤ exp ((ε+B)*j) := by
  have he : B ≤ exp B := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  rw [Still.charge,add_mul,exp_add,mul_comm B,exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ hB hn).trans (pow_le_pow_left₀ (zero_le_one.trans hB) he _))
    (exp_pos _).le

theorem observed (h : Survey.sites K Y p ⊆ S)
    (hb : Baseline U s (-(j:ℤ)))
    (he : ∀ V, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := V) = mean q V)
    (x : X) (mark : Fin 2 → A → ℝ) (E : Finset (Survey.Index p))
    (hB : 1 ≤ B) (hn : E.card ≤ j)
    (ho : let T := Survey.panel K Y mark p
          ∑ o ∈ T.atoms, mean q T.sites (T.joint o) *
            testNorm k 1 (Still.values T (Profile.test U s (-(j:ℤ))) x E o)^4 ≤
              (exp (1*j)*B^E.card)^4) :
    let T := Survey.panel K Y mark p
    BoundedJet (baseline (TreeJet.table hb S x)) k 4 (exp ((1+B)*j))
      (report (Still.channel h) (Still.values T (Profile.test U s (-(j:ℤ))) x E)) := by
  intro T
  refine Lag.Puncture.Condition.reported _ _ (exp_pos _).le ?_
  exact (Still.measured h hb he x mark
    (fun o => testNorm k 1 (Still.values T (Profile.test U s (-(j:ℤ))) x E o)^4)).trans_le
    (ho.trans (pow_le_pow_left₀ (Still.charge_nonneg hB _ _ _) (amplitude hB hn 1) _))

omit [MeasurableSingletonClass A] in
theorem positive (hb : Baseline U s (-(j:ℤ)))
    (he : ∀ V, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := V) = mean q V) :
    ∀ V a, 0 < entries q V a := by
  intro V a
  rw [← TreeJet.Adjust.probability hb (0 : X) he]
  exact (TreeJet.table hb V (0 : X)).positive a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
