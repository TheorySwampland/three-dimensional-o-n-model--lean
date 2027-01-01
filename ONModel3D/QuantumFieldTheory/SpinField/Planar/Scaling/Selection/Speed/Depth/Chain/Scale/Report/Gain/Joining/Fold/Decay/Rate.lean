module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one contraction rate for the finite list of moments needed
in the triangular induction. Each subinterval may start at a different
member of the given orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

open NonGaussian
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {L₀ : ℕ}

def Rate (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (L₀ r : ℕ) (C c : ℝ) :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m M t i : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ ε : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ),
    (0:Site) ∉ K.cell → 0 < m → ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ t →
    (∀ j < t, K.push (q j) = q (j+1)) → i ≤ t → i ≤ M → 4 ≤ M →
    ∀ f : Test A M, normAt (q i) r (Reverse.centered hc hκ hq le_rfl i f) ≤
      C*(1+(M:ℝ))*exp (-(c*i))*normAt (q 0) (2*r) f

theorem Rate.weaken (h : Rate ν η L₀ r C c) (hp : 0 ≤ C)
    (hC : C ≤ D) (ha : a ≤ c) : Rate ν η L₀ r D a := by
  intro A _ _ _ _ m M t i K q κ ε hc hκ hq h₀ hm he hv hs hi hi' hM f
  have hd := hp.trans hC
  exact (h hc hκ hq h₀ hm he hv hs hi hi' hM f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity))
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))))
        (Real.exp_pos _).le (by positivity)) (normAt_nonneg ..))

theorem rates (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ n : ℕ, ∃ C ≥ (1:ℝ), ∃ c > (0:ℝ),
      ∀ r : ℕ, 2 ≤ r → r ≤ n → Rate ν η L₀ r C c := by
  obtain ⟨η,hη,L₀,h⟩ := full_time hν
  refine ⟨η,hη,L₀,?_⟩
  intro n
  induction n with
  | zero => exact ⟨1,le_rfl,1,one_pos,by intros; omega⟩
  | succ n ih =>
    obtain ⟨C,hC,c,hc,h₀⟩ := ih
    by_cases he : 2 ≤ n+1
    · obtain ⟨D,hD,d,hd,h'⟩ := h _ he
      have h₁ : Rate ν η L₀ (n+1) D d :=
        fun hc hκ hq => h' hc hκ hq le_rfl
      refine ⟨max C D,hC.trans (le_max_left ..),min c d,lt_min hc hd,fun r hr hi => ?_⟩
      rcases hi.eq_or_lt with hi|hi
      · subst r
        exact h₁.weaken hD.le (le_max_right ..) (min_le_right ..)
      exact Rate.weaken (h₀ r hr (by omega)) (zero_le_one.trans hC)
        (le_max_left ..) (min_le_left ..)
    exact ⟨C,hC,c,hc,fun r hr hi => False.elim (by omega)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
