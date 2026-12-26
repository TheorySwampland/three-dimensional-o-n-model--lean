module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate.Ratio

/-! Collecting the explicit insertion prices and the remainder with the ordinary grid charge. -/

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

def bonus (l m : ℕ) (X Y : ℝ) (o t : ℕ) (P : ℝ) :=
  (l:ℝ)^(5*(2*m)) * (P^m * discount X Y o t m)

def value (P X s ε η : ℝ) (m : ℕ) := (P * X^(exponent s ε η))^m

theorem value_nonneg (hp : 0 ≤ P) (hx : 0 ≤ X) (s ε η : ℝ) (m : ℕ) :
    0 ≤ value P X s ε η m := by unfold value; positivity

theorem bonus_nonneg (hx : 0 ≤ X) (hy : 0 ≤ Y) (hP : 1 ≤ P) (l m o t : ℕ) :
    0 ≤ bonus l m X Y o t P :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) (discount_nonneg hx hy o t m))

theorem Setup.pair_bonus (hs : Setup i j ν R g W m l d J C L s η)
    (hp : Budget K o k b P) (h : A.Good g W R k K ε b)
    (hu : 1 ≤ u) (hy : 0 < Y) (hY : Y ≤ 24*u) (r : Fin n → Fin B)
    (hne : S.Nonempty) (hm : #S ≤ m) :
    pairBonus A K l d o (Position.gap W u) m b r S ≤ bonus l m (R/W:ℝ) Y o #S P := by
  have hb := h.shift.one_le
  have hg : 0 ≤ Source.gain := by unfold Source.gain; positivity
  have hi := Insert.mass_ge K o
  refine mul_le_mul_of_nonneg_left (hs.gain hp.one
    (mass (by positivity) hp.one hp.shifts (card_pos.2 hne) hm)
    (product hy hp.one hm ?_ (fun t _ => hp.pair h hs.scales.w_one hu hy hY r t))) (by positivity)
  intro t _
  unfold pairCost
  positivity

theorem Setup.single_bonus (hs : Setup i j ν R g W m l d J C L s η)
    (hp : Budget K o k b P) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (ho : ∀ t ∈ F, t ∉ A.T) (ht : ∀ t ∈ F, A.c t ≠ 1)
    (hne : F.Nonempty) (hm : #F ≤ m) :
    singleBonus A l d k m b F ≤ bonus l m (R/W:ℝ) ((R/W:ℝ)^ε) k #F P := by
  have hb := h.shift.one_le
  have hg : 0 ≤ Source.gain := by unfold Source.gain; positivity
  have hx := zero_lt_one.trans_le hs.scales.ratio
  refine mul_le_mul_of_nonneg_left (hs.gain hp.one
    (mass (by positivity) hp.one hp.rows (card_pos.2 hne) hm)
    (product (by positivity) hp.one hm ?_
      (fun t hh => hp.single hs.scales h he (ho _ hh) (ht _ hh)))) (by positivity)
  intro t _
  unfold singleCost
  positivity

theorem Setup.signed_value (hs : Setup i j ν R g W m l d J C L s η)
    (hb : 0 ≤ b) (hP : 1 ≤ P) (hy : 0 ≤ Y) (ε : ℝ) (o t : ℕ) :
    bonus l m (R/W:ℝ) Y o t P *
      Test.charge i j ν R l W C (double i j ν R * (R/W:ℝ)^(1+η)) b s ε m ^ m ≤
    Estimate.value (P*cost b C L) (R/W:ℝ) s ε η m * discount (R/W:ℝ) Y o t m := by
  have hc := hs.charge hb ε
  have hx := zero_lt_one.trans_le hs.scales.ratio
  have hd := discount_nonneg hx.le hy o t m
  have hh := Test.charge_nonneg i j ν R l W C (double i j ν R * (R/W:ℝ)^(1+η)) hb s ε m
  rw [bonus, show 5*(2*m) = 10*m by omega,pow_mul,Estimate.value]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hP) (mul_nonneg (by positivity) hh))
      (show P * _ ≤ P * cost b C L * (R/W:ℝ)^(exponent s ε η) from
        (mul_le_mul_of_nonneg_left hc (zero_le_one.trans hP)).trans_eq (by ring)) _) hd)
  simp only [mul_pow]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate
end
