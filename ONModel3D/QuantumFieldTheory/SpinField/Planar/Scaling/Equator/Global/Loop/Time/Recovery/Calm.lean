module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Budget.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quiet estimates with the table index fixed first. The loss
constant is allowed to vanish. Enlarging it by one lets the same
transport argument treat exactly flat tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

structure Calm (S : Finset Sweep.Site → ℝ) (α p z γ : ℝ) (t : ℕ → ℝ) : Prop where
  alpha : 0 < α
  slow : α < 1/64
  power : p ∈ Ioc (0:ℝ) (1/384)
  size : exp z ≤ 1/32
  gamma : 0 < γ
  fast : γ ≤ 7/50
  late : Tendsto t atTop atTop
  level : ∃ q C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
    ∀ u : ℝ, |u| ≤ A →
      |table (potential S α p) z j (t i+u) - q| ≤ C * exp (-γ*j)
  cost : ∀ a b : ℝ, a ≤ b → ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop,
    (∫ s in a..b, Drift.reading S α p j (aperture z j) (t i+s)) ≤ C * exp (-γ*j)

private theorem increase (C γ : ℝ) (j : ℕ) :
    lossRate C γ j ≤ lossRate (C+1) γ j :=
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le

theorem calm (ha : 0 < α) (ha' : α < 1/64) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hz : exp z ≤ 1/32) (hC : 0 ≤ C) (hγ : 0 < γ) (he : γ ≤ 7/50)
    (hangle : Window.Angle (potential S α p) z (1/128) T (lossRate C γ))
    (hb : Quiet.Budget (table (potential S α p) z)
      (fun j => Drift.reading S α p j (aperture z j)) T (lossRate C γ) 1)
    (hD : 2048 ≤ D) (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop)
    (hlate : ∀ᶠ i in atTop, T (k i) + 2*Quiet.width D (k i) ≤ t i)
    (hflat : Window.Flat (table (potential S α p) z ∘ k) (Quiet.width D ∘ k) t q) :
    Calm S α p z γ t := by
  have hA : Window.Angle (potential S α p) z (1/128) T (lossRate (C+1) γ) := by
    refine ⟨hangle.threshold,hangle.speed,?_⟩
    filter_upwards [hangle.control] with j hj s hs x hx
    have hd := hj s hs x hx
    exact ⟨hd.diff,hd.angular,(neg_le_neg (increase C γ j)).trans hd.lower⟩
  have hB : Quiet.Budget (table (potential S α p) z)
      (fun j => Drift.reading S α p j (aperture z j)) T (lossRate (C+1) γ) 1 := by
    refine ⟨hb.pos,hb.nonneg,hb.continuous,?_⟩
    filter_upwards [hb.bound] with j hj u v hu huv
    exact (hj u v hu huv).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (increase C γ j) (sub_nonneg.mpr huv)))
  have hD' : 0 ≤ D := by linarith
  have hf := (Quiet.tables hA hγ hD' (by linarith)).1.fixed (by positivity) hγ
    (Quiet.room hD') hk hlate hflat
  let B := 1 + D/(1-exp (-γ))
  have hi : 0 < 1-exp (-γ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hγ))
  have hB' : 0 ≤ B := by unfold B; positivity
  refine ⟨ha,ha',hp,hz,hγ,he,ht,⟨q,B*(C+1),by positivity,?_⟩,?_⟩
  · intro A
    simpa only [B,lossRate,mul_assoc] using hf A
  intro a b hab
  have hu := sub_nonneg.mpr hab
  refine ⟨(2*B+(b-a))*(C+1),by positivity,?_⟩
  simpa only [B,lossRate,one_mul,mul_assoc] using hB.fixed ht hf hab

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
