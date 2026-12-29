module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual.Cut
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The time and all spatial screens are chosen before knowing either
report history or the dual column. Only the response on the inside of
these screens is charged to the weighted distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Real MeasureTheory NonGaussian Reference
open Meet.Reading (record)
open Meet.Clipping (direct)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

def Tested {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (p : ℕ → Letters A) (k N₀ m t : ℕ) (d U : ℝ) (s : ℕ → ℕ) (h : ∀ N, N ≤ s N) : Prop :=
  ∀ N : ℕ, ∀ f : Word A N → ℝ,
    mixtureMoment (record (p 0) (q 0) (box N)) (conjExponent (k:ℝ)) f ≤ 1 →
    (∀ x, |f x| ≤ d ^ (-(N₀:ℝ))) →
    |core hc hκ hq (h N) t p f| ≤ (1+(N:ℝ))^m * U

theorem response {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ (κ : ℝ) (r : ℕ),
      ∃ H₀ ≥ (1:ℝ), ∀ H ≥ H₀, ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ J a : ℕ,
      ∃ C > (0:ℝ), ∃ b : ℕ, ∀ d : ℝ, 0 < d → d ≤ δ →
      ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ C₀ * (1-Real.log d) ∧
      ∃ s : ℕ → ℕ, ∃ h : ∀ N, N ≤ s N,
        (∀ N, N+16 ≤ s N) ∧
        (∀ N : ℕ, H * (1+(N:ℝ)+(1-log d)) ≤ s N) ∧
        (∀ N : ℕ, (s N:ℝ) ≤ C₀ * (H+3) * (1+(N:ℝ)+(1-log d))) ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {K : Channel (width r) A} {ε : ℝ} {p q : ℕ → Letters A} {k m : ℕ} {U : ℝ}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ t (2*J) a d p q),
        (0:Site) ∉ K.cell → 0 < r → ε ≤ η → N₀+2 ≤ 2*J → 2 ≤ k → k ≤ J →
        3 ≤ (N₀:ℝ) * (conjExponent (k:ℝ) - 1) → 0 ≤ U →
        Tested hc hκ I.right p k N₀ m t d U s h →
        distance k (max b m) (p 0) (q 0) ≤ U + C*d^(7/4:ℝ) := by
  obtain ⟨η,hη,L₀,h⟩ := expansion hν
  refine ⟨η,hη,L₀,fun N₀ => ?_⟩
  obtain ⟨C₀,hC₀,h₀⟩ := h N₀
  refine ⟨C₀,hC₀,fun κ r => ?_⟩
  obtain ⟨H₀,hH₀,h₁⟩ := h₀ κ r
  refine ⟨H₀,hH₀,fun H hH => ?_⟩
  obtain ⟨δ,hδ,hδ',h₂⟩ := h₁ H hH
  refine ⟨δ,hδ,hδ',fun J a => ?_⟩
  obtain ⟨C,hC,b,h₃⟩ := h₂ J a
  refine ⟨C+1,by positivity,b,fun d hd hd' => ?_⟩
  obtain ⟨t,ht,ht',h₄⟩ := h₃ d hd hd'
  choose s h hs hlo hhi he using h₄
  refine ⟨t,ht,ht',s,h,hs,hlo,hhi,?_⟩
  intro A _ _ _ _ K ε p q k m U hc hκ I ho hr' hε hN hk hJ hN' hU htest
  have hunit := hd'.trans hδ'
  have hr : (k:ℝ).HolderConjugate (conjExponent (k:ℝ)) :=
    HolderConjugate.conjExponent (by exact_mod_cast (show 1 < k from hk))
  have hpow : d^3 ≤ d^(7/4:ℝ) := by
    rw [← Real.rpow_ofNat d 3]
    exact Real.rpow_le_rpow_of_exponent_ge hd hunit (by norm_num)
  let v := U + C * d ^ (7/4:ℝ)
  have hv : 0 ≤ v := by unfold v; positivity
  have hfinal : v + d^3 ≤ U + (C+1) * d^(7/4:ℝ) := by
    unfold v
    linarith only [hpow]
  refine (distance_of_clipped_dual hk (max b m) (p 0) (q 0) hd hunit hN' ?_).trans hfinal
  intro N f hf hb
  have he := he N hc hκ I f ho hr' hε hN hJ hr hf hb
  have hrd := htest N f hf hb
  let w := 1 + (N:ℝ)
  have hw : 1 ≤ w := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hm : w^m * U ≤ w^(max b m) * U :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw (le_max_right _ _)) hU
  have hbk : C * w^b * d^(7/4:ℝ) ≤ C * w^(max b m) * d^(7/4:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hw (le_max_left _ _)) hC.le) (by positivity)
  have h₀ : 0 ≤ w := zero_le_one.trans hw
  calc
    _ ≤ |direct (record (p 0) (q 0) (box N)) f - core hc hκ I.right (h N) t p f| +
        |core hc hκ I.right (h N) t p f| := by
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      rw [sub_add_cancel]
    _ ≤ C * w^(max b m) * d^(7/4:ℝ) + w^(max b m) * U :=
      add_le_add (he.trans hbk) (hrd.trans hm)
    _ = w^(max b m) * v := by unfold v; ring
    _ ≤ 2 * w^(max b m) * v := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (pow_nonneg h₀ _) one_le_two) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
