module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Average
import Mathlib.Tactic.Ring

/-! An arbitrary exterior trajectory splits into two real trajectories. After the real Gaussian tests have been identified, the full test has the same imaginary period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Filter Set
open Real (exp)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial unitRadial)
open scoped Topology InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {r t R d K : ℝ} {z x y : H} {X : ℝ → H}
    (h : Heats J l p) (f : Compatible J l p X)
local notation "A₀" => radial J l p
local notation "L₀" => Cone.inverse J l p
variable [CompleteSpace H] {E : StandardSubspace H}
local notation "U₀" => unitary E

open MeasureTheory
open Twist (Moderate test)
open Twist.Smear (weight test_value integrable_product)
open scoped Real
variable {a b c : ℝ → ℂ} {n : ℕ} {α : ℂ}

def Periodic (a : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → Function.Periodic (test a n) ((2:ℂ)*π*Complex.I)


theorem test_add (ha : Moderate a) (hb : Moderate b) (hn : 0 < n)
    (he : ∀ t, c t = a t + α * b t) (z : ℂ) :
    test c n z = test a n z + α * test b n z := by
  rw [← test_value hn,← test_value hn,← test_value hn,← integral_const_mul,
    ← integral_add (integrable_product ha n z) ((integrable_product hb n z).const_mul α)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [he]
  ring

theorem periodic_add (ha : Moderate a) (hb : Moderate b)
    (he : ∀ t, c t = a t + α * b t) (ha' : Periodic a) (hb' : Periodic b) :
    Periodic c := by
  intro n hn z
  rw [test_add ha hb hn he,test_add ha hb hn he z,ha' n hn z,hb' n hn z]

theorem moderate_parts (ha : Continuous a) (hb : Continuous b) (hc : Moderate c)
    (hr : ∀ t, conj (a t) = a t) (hi : ∀ t, conj (b t) = b t)
    (he : ∀ t, c t = a t + conj Complex.I * b t) : Moderate a ∧ Moderate b := by
  obtain ⟨_,C,hC,hh⟩ := hc
  have hs (t : ℝ) : a t = ((c t).re : ℂ) ∧ b t = -((c t).im : ℂ) := by
    have hx : (a t).im = 0 := Complex.conj_eq_iff_im.mp (hr t)
    have hy : (b t).im = 0 := Complex.conj_eq_iff_im.mp (hi t)
    rw [he]
    constructor <;> apply Complex.ext <;> simp [hx,hy]
  refine ⟨⟨ha,C,hC,fun t => ?_⟩,hb,C,hC,fun t => ?_⟩
  · rw [(hs t).1,Complex.norm_real]
    exact (Complex.abs_re_le_norm _).trans (hh t)
  rw [(hs t).2,norm_neg,Complex.norm_real]
  exact (Complex.abs_im_le_norm _).trans (hh t)

include h f in
theorem Admissible.fixed (hz : Admissible J l p E z)
    (hi : ∀ r ∈ Ioo (0:ℝ) 1, J.act (X r) = X r)
    (he : ∀ t, J.act (U₀ (-t) z) = U₀ (-t) z) (t : ℝ) :
    conj (trajectory J l p E X z t) = trajectory J l p E X z t := by
  obtain ⟨r,hr,ha⟩ := (hz.near_one t).exists
  exact value_real h f hr ha (hi _ hr) (he t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
