module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate.Scale

/-! Simultaneous ordinary and signed bounds on every admissible grid at a fast record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

structure Setup (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R g W m l d J : ℕ) (C L s η : ℝ) : Prop where
  hr : IsReflectionPositiveState ν.toMeasure
  scales : Rough.Scales g W R s
  value : 0 < double i j ν R
  joint : Block.Input i j ν l W g C (double i j ν R * (R/W:ℝ)^(1+η))
  signed : Fee.Input i j ν l J W (double i j ν R * (R/W:ℝ)^(1+η))
  levels : Merge.Levels ((l:ℝ)^20) (W:ℝ) J
  size : 1 ≤ l
  large : 4*m ≤ d
  le : d ≤ l
  gap : 8*⌊(W:ℝ)/(l:ℝ)^20⌋₊ ≤ g
  limit : (l:ℝ) ≤ L*(R/W:ℝ)^s
  tail : Fee.remainder l d ≤ fall (R/W:ℝ) 100 m

theorem record {β : ℝ} (h : Setting β ν i j) (hs : 0 < s)
    (hη : 0 < η) (hη' : η ≤ 0.0001) (C₀ : ℝ) :
    ∃ C ≥ (1:ℝ), ∃ L ≥ (1:ℝ), ∀ R : ℕ, IsRecord (double i j ν) (1+η) C₀ R →
      ∀ g W : ℕ, Rough.Scales g W R s → ∀ m : ℕ, (m:ℝ) ≤ 2*(R/W:ℝ)^s →
        ∃ l d J : ℕ, Setup i j ν R g W m l d J C L s η := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (4:ℝ) (1/s))
  have ha₀ : 4 ≤ a := by exact_mod_cast (le_max_left _ _).trans ha.le
  have ha₁ : 1 ≤ s*a := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).1 ((le_max_right _ _).trans ha.le)
  obtain ⟨n₁,C,hC,_,h₁⟩ := Block.record_input h
    (show 0 ≤ 1+η by linarith) (by linarith) C₀
  obtain ⟨n₂,hn₂,h₂⟩ := Fee.record h (show 1 ≤ 1+η by linarith) (by linarith) C₀
  let n₀ := max (2*a) (max n₁ n₂)
  refine ⟨C,hC,(n₀:ℝ)+1,by simp,fun R hr g W hw m hm => ?_⟩
  obtain ⟨l,d,hl,hd,hd',hg,hL,ht⟩ := size hw hs ha₀ ha₁ (show 2*a ≤ n₀ from le_max_left _ _) hm
  have hl₁ : n₁ ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have hl₂ : n₂ ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  have hw₀ : 1 ≤ (W:ℝ) := by exact_mod_cast hw.w_one
  obtain ⟨J,hj⟩ := Merge.exists_levels (show 1 < (l:ℝ)^20 by
    exact one_lt_pow₀ (by exact_mod_cast (show 1 < l by omega)) (by decide)) hw₀
  have hR := hw.w_one.trans hw.le
  exact ⟨l,d,J,(Current.signed h.state).1,hw,(Growth.profile h.state h.ne).double_pos R,
    h₁ l hl₁ R hR hr W hw.w_one hw.le g (by omega),
    h₂ l hl₂ R hR hr W hw₀ (by exact_mod_cast hw.le) J hj,hj,by omega,hd,hd',hg,hL,ht⟩

def exponent (s ε η : ℝ) := -1 + 2*η + 7015*s + 6*ε

def cost (b C L : ℝ) := Rough.cost b * (C*L)^7012

theorem cost_one (hb : 0 ≤ b) (hC : 1 ≤ C) (hL : 1 ≤ L) : 1 ≤ cost b C L :=
  one_le_mul_of_one_le_of_one_le (Rough.cost_one hb)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC hL))

theorem Setup.charge (h : Setup i j ν R g W m l d J C L s η) (hb : 0 ≤ b) (ε : ℝ) :
    (l:ℝ)^10 * Test.charge i j ν R l W C (double i j ν R * (R/W:ℝ)^(1+η)) b s ε m ≤
      cost b C L * (R/W:ℝ)^(exponent s ε η) := by
  have hx := zero_lt_one.trans_le h.scales.ratio
  have hC := h.joint.bnd
  have hc := Rough.cost_one hb
  have h₁ : (l:ℝ) ≤ C*l := le_mul_of_one_le_left (by positivity) hC
  have h₂ : ((2*m:ℕ):ℝ) ≤ C*l := (Nat.cast_le.2
    (show 2*m ≤ l by have := h.large.trans h.le; omega)).trans h₁
  have h₃ : (C*l)^7012 ≤ (C*L)^7012 * ((R/W:ℝ)^s)^7012 := by
    rw [← mul_pow,mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h.limit (by positivity)) _
  rw [Test.charge,Test.rate,h.scales.rate h.value]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 10)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2) (by positivity)) (by positivity))
    (by positivity) (by positivity)).trans ?_
  calc
    _ = Rough.cost b * (C*l)^7012 * (R/W:ℝ)^(3*s+6*ε + (-1+2*η)) := by
      rw [Real.rpow_add hx (3*s+6*ε),show 7012 = 10+(2+7000) by rfl,pow_add,pow_add]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by positivity))
        (by positivity)).trans_eq ?_
      rw [cost,← mul_assoc (Rough.cost b),mul_assoc (Rough.cost b * _),← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx]
      congr 2
      unfold exponent
      push_cast
      ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate
end
