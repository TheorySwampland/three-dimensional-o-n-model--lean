module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Temporal decay of the centered reverse iteration on a common
box, together with the uncentered estimate at every intervening visit. -/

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

open PowerSeries WordJet WordJet.Refine WordJet.Shield
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment attach)
open Marginal.Correction (stack reciprocal)
variable {d e s : ℕ} {F : Word A M → Direction} {p : Letters A}
  {hp : ∀ S x, 0 < entries p S x}

open Recovery.Layer.Band.Tree (combine le_combine extract)
variable [Nonempty A] (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
  (hq : ∀ j, Lower (q j) κ)
  {W : Word A (combine M m) → Direction} {G : ℕ → Word A M → Direction}
  {mode : Bool} {J : ℕ}

variable {V : ℕ → Word A (combine M m) → Direction}

def Uniform (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (L₀ k r J a : ℕ)
    (C c : ℝ) :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m M n : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ ε U D : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ),
    (0:Site) ∉ K.cell → 0 < m → ε ≤ η →
    (∀ j < n, Temporal.Realized ν hc (q j) ε L₀ (n-j)) →
    (∀ j < n, K.push (q j) = q (j+1)) → n ≤ M → 4 ≤ M → 1 ≤ U → 0 ≤ D →
    ∀ (V : ℕ → Word A (combine M m) → Direction) (G : ℕ → Word A M → Direction),
    (∀ j < n, ∀ x, constantCoeff (V j x) = 1) →
    (∀ j < n, BoundedJet (law hκ hq j (combine M m)) k J U (V j)) →
    BoundedJet (law hκ hq 0 M) k J D (G 0) →
    (∀ j < n, G (j+1) = move hc hκ hq j (V j) (G j)) →
    ∀ t ≤ n, let P := C*(1+M)^a*U^a*D
             BoundedJet (law hκ hq t M) k r P (G t) ∧
               BoundedJet (law hκ hq t M) k r (P*exp (-(c*t)))
                 (fun x => G t x-Shield.average univ (law hκ hq t M).mass (G t))

theorem actual (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k r : ℕ, 2 ≤ r →
      ∃ C ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ a J : ℕ, 0 < J ∧ Uniform ν η L₀ k r J a C c := by
  obtain ⟨η,hη,L₀,h⟩ := rates hν
  refine ⟨η,hη,L₀,fun k r hr => ?_⟩
  obtain ⟨C,hC,c,hc,h₁⟩ := h (level k r 0)
  let H := max 1 (prefactor k C c)
  have hp : 0 < r := by omega
  refine ⟨H,le_max_left ..,c,hc,degree k,slots k r,by unfold slots level; positivity,?_⟩
  intro A _ _ _ _ m M n K q κ ε U D hK hκ hq ho hm he hv hs hn hM hU hD V G hV hw hi hg t ht P
  have h₂ : Path hK hκ hq V G k r n false C c 0 U D :=
    ⟨hr,hn,hC,hU,hD,hc.le,hs,hV,hw,hi,hg,fun l hl d _ =>
      gross hK hκ hq (hp.trans_le (level_low ..)) (by linarith only [hC])
        (fun i h' => hs i (h'.trans_le hl))⟩
  have h₃ : Path hK hκ hq V G k r n true C c c U D := by
    refine ⟨hr,hn,hC,hU,hD,le_rfl,hs,hV,hw,hi,hg,?_⟩
    intro l hl d _
    have hd := hr.trans (level_low k d r)
    exact Rate.segment (h₁ _ hd (level_high ..)) hC hd hK hκ hq ho hm he hv hs hn hM hl
  have hu := zero_lt_one.trans_le hU
  have h₄ : D*budget k M C c U^(k+1) ≤ P := by
    have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show prefactor k C c ≤ H from le_max_right ..)
      (show 0 ≤ (1+(M:ℝ))^degree k by positivity)) (pow_nonneg hu.le (degree k))
    exact (mul_le_mul_of_nonneg_left ((polynomial k M hC c hU).trans h₅) hD).trans_eq
      (by unfold P; ring)
  have h₆ := h₂.bound ht
  rw [zero_mul,neg_zero,Real.exp_zero,mul_one] at h₆
  exact ⟨h₆.mono h₄,(h₃.bound ht).mono (mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
