module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The retained subword has its original moment under the selected observation alone. Its exponential cost in word length is measured per observation window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

open Density.Still (selected)
open Meet.Mixing (mean)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {v : Letters A} {H J L W ε : ℝ} {n : ℕ}
    (hb : Baseline U s (-(j:ℤ))) (x : X)
    (he : ∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := T) = mean v T)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)
local notation "Q₀" => TreeJet.table hb S x
local notation "L₀" => Profile.test U s (-(j:ℤ))
local notation "T₀" => Survey.panel K Y₀ mark p

def Subwords (hb : Baseline U s (-(j:ℤ))) (x : X)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S) (mark : Fin 2 → A → ℝ)
    (k n : ℕ) (A₀ : ℝ) :=
  ∀ E : Finset (Index p),
    ∑ o, (TreeJet.table hb S x).charge (selected h E) o *
      testNorm k 1 (Density.Still.retained (K := K) (Y := Y₀) (w := p) mark L₀ x E o)^n ≤ A₀^n

include he in
set_option maxHeartbeats 1700000 in
theorem subwords (hJ : 1 ≤ J) (hl : (p.length:ℝ) ≤ L*W)
    (hp : (T₀).Positive (mean v (T₀).sites))
    (hc : Density.Unchanged.Covered T₀ L₀ (mean v (T₀).sites) x k n J (exp (ε*j))) :
    Subwords hb x h mark k n (exp (J*L*W)*exp (ε*j)) := by
  intro E
  rw [← Density.Still.selected_mass]
  simp only [Density.Still.retained_eq]
  rw [Density.Still.measured h hb he x mark]
  have hz := zero_le_one.trans hJ
  have hE : (E.card:ℝ) ≤ L*W :=
    (Nat.cast_le.mpr ((card_le_univ E).trans (by simp [Index]))).trans hl
  have ht : J^E.card ≤ exp (J*L*W) := by
    refine (pow_le_pow_left₀ hz
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_natCast_mul,Real.exp_le_exp,mul_comm _ J,mul_assoc]
    exact mul_le_mul_of_nonneg_left hE hz
  refine le_trans ?_ (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg hz E.card))
    ((mul_le_mul_of_nonneg_left ht (Real.exp_pos (ε*j)).le).trans_eq (mul_comm ..)) n)
  exact Density.Unchanged.Covered.moment _ _ _ _ hc hp (pow_nonneg hz _)
    fun _ _ _ hh => Density.Unchanged.Bounded.product _ _ _ hh E (subset_univ _)

theorem lowered {Ω I : Type} [Fintype Ω] [Fintype I] (Q : Model Ω)
    (P : Kernel Ω I) (u : I → Direction) (hH : 0 ≤ H)
    (hm : ∑ i, Q.charge P i * testNorm k 1 (u i)^(2*n) ≤ H^(2*n)) :
    ∑ i, Q.charge P i * testNorm k 1 (u i)^n ≤ H^n := by
  rw [Nat.mul_comm 2 n] at hm
  simp only [pow_mul] at hm
  have ht : ∑ i, Q.charge P i * (1:ℝ)^2 ≤ 1^2 := by simp [Q.charge_total]
  simpa only [mul_one] using WordJet.cauchy (X := fun i => testNorm k 1 (u i)^n)
    (Y := fun _ => 1) (pow_nonneg hH n) zero_le_one (fun _ _ => Q.charge_nonneg ..) hm ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
