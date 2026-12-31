module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Coin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mixed physical sensor is a padded report of exactly the active coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Reading (project)
open UniqueCFT.Report (Law)
open Ladder (Level Table)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X A : Type} [Fintype X] {m n N L : ℕ} {b : Site → X → A}
    {D : Sensor X 0 L} {ν : ProbabilityMeasure Ω}
variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    {P : Sensor F 0 L} {Q : Sensor C 0 L} {a : X → F} {c : X → C}

def branch (a : X → F) (c : X → C) (S : Finset Site) (i : Site) (x : X) : F ⊕ C :=
  if i ∈ S then Sum.inl (a x) else Sum.inr (c x)

def mixedLevel (ha : Reads D P a) (hc : Reads D Q c) (S : Finset Site) (i : Site) :
    Level X (F × C) where
  prob x y := if i ∈ S then output a x y.1 * (Fintype.card C:ℝ)⁻¹
    else output c x y.2 * (Fintype.card F:ℝ)⁻¹
  nonneg x y := by
    split
    · exact mul_nonneg (ha.under.nonneg _ _) (by positivity)
    exact mul_nonneg (hc.under.nonneg _ _) (by positivity)
  total x := by
    rw [Fintype.sum_prod_type]
    have hF : (Fintype.card F:ℝ) ≠ 0 := by positivity
    have hC : (Fintype.card C:ℝ) ≠ 0 := by positivity
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul,
        ha.under.total,one_mul,mul_inv_cancel₀ hC]
    simp only [ite_eq_right hi,← sum_mul,hc.under.total,sum_const,card_univ,nsmul_eq_mul,
      one_mul,mul_inv_cancel₀ hF]
  reached y := by
    by_cases hi : i ∈ S
    · obtain ⟨x,hx⟩ := ha.surjective y.1
      refine ⟨x,?_⟩
      simp only [ite_eq_left hi,output,hx,ite_true,one_mul]
      positivity
    obtain ⟨x,hx⟩ := hc.surjective y.2
    refine ⟨x,?_⟩
    simp only [ite_eq_right hi,output,hx,ite_true,one_mul]
    positivity

def mixedPadding (ha : Reads D P a) (hc : Reads D Q c) (S : Finset Site) :
    Padding (branch a c S) (mixedLevel ha hc S) where
  decode i y := if i ∈ S then (ha.surjective y.1).choose else (hc.surjective y.2).choose
  recover i x y h := by
    by_cases hi : i ∈ S
    · have he : a x = y.1 := by
        by_contra hn
        exact h (by simp [mixedLevel,output,hi,hn])
      simp only [branch,ite_eq_left hi,(ha.surjective _).choose_spec,he]
    have he : c x = y.2 := by
      by_contra hn
      exact h (by simp [mixedLevel,output,hi,hn])
    simp only [branch,ite_eq_right hi,(hc.surjective _).choose_spec,he]
  depends i x y he := by
    by_cases hi : i ∈ S
    · have h : a x = a y := by simpa [branch,hi] using he
      simp only [mixedLevel,ite_eq_left hi,output,h]
    have h : c x = c y := by simpa [branch,hi] using he
    simp only [mixedLevel,ite_eq_right hi,output,h]

theorem through_mixed (ha : Reads D P a) (hc : Reads D Q c) (S : Finset Site) :
    Ladder.through D (mixedLevel ha hc S) = Tier.mix P Q S := by
  have he : (Ladder.through D (mixedLevel ha hc S)).read = (Tier.mix P Q S).read := by
    funext σ i
    refine UniqueCFT.Report.Law.ext (funext fun y => ?_)
    by_cases hi : i ∈ S
    · rw [Tier.mix_in (mem_coe.mpr hi),ha.under.read]
      simp only [Ladder.through,mixedLevel,ite_eq_left hi,sum_mul,mul_assoc]
    rw [Tier.mix_out (show i ∉ (S : Set Site) from hi),hc.under.read,mul_comm]
    simp only [Ladder.through,mixedLevel,ite_eq_right hi,sum_mul,mul_assoc]
  generalize Ladder.through D (mixedLevel ha hc S) = R at *
  generalize Tier.mix P Q S = T at *
  cases R
  cases T
  cases he
  rfl

open Real (exp)

theorem branch_barrier (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ M d : ℝ, 0 < δ ∧ 0 < M ∧ 0 < d ∧
    ∀ {X F C : Type} [Fintype X] [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
      [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
      {m n N L : ℕ} {D : Sensor X 0 L} {P : Sensor F 0 L} {Q : Sensor C 0 L} {a : X → F} {c : X → C},
      Reads D P a → Reads D Q c → Tier.Masks P Q δ → ∀ (S : Finset Site) (h : box n ⊆ box N),
      2*m+32 ≤ n → Barrier (field ν D (box N)) (branch a c S) m h (M * exp (-(d*n))) := by
  obtain ⟨δ,M,d,hδ,hM,hd,hs⟩ := barrier hν
  refine ⟨δ,M,d,hδ,hM,hd,?_⟩
  intro X F C _ _ _ _ _ _ _ _ _ m n N L D P Q a c ha hc hm S h hn
  refine hs (mixedPadding ha hc S) h hn ?_
  rw [through_mixed]
  exact hm S n (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
