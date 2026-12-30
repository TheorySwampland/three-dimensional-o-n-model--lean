module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Journey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One channel in a chain. Its limiting correction keeps the finite
bills as exponentially accurate representatives. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

open Meet.Reading (Hilbert)
open Tier (drop exch Slim lo Glides Stair through)
open NonGaussian Filter
open Real (exp)
open scoped Topology

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {O : Sensor B 0 L} {p : Letters B} {κ δ d d' A A' M : ℝ}
    {h : Reported ν p O κ δ} {hh : Homogeneous p} {k n : ℕ}
    {f g : Payment X} {Z Z' : Hilbert p}

open Recovery.Layer.Band (domain)

private theorem observed_sub [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (s : Stair ν p P K O (fun z => T z.2) κ δ) (hr : Tier.Under (coarse P K) O T) (r : ℕ) :
    s.report.vector (drop (duo P K) O (fun z => T z.2) (r+1+r) (Tier.gap P (coarse P K) r)) =
      observed s.report (coarse P K) T r - observed s.report P (through K T) r := by
  have h₁ := (Tier.corner_local s.report.positive s.report.one s.rough r).toLocal.mono (Nat.le_add_right _ r)
  have h₂ := (Tier.corner_local s.report.positive s.report.one s.fine r).toLocal.mono (Nat.le_add_right _ r)
  have h₃ := Tier.under_fine s.under hr.nonneg
  have he : drop (duo P K) O (fun a b => T a.2 b) (r+1+r) (Tier.gap P (coarse P K) r) =
      fun w σ => drop (coarse P K) O T (r+1+r) (Tier.corner (coarse P K) r) w σ -
        drop P O (through K T) (r+1+r) (Tier.corner P r) w σ := by
    rw [← Tier.drop_rough (P := P) (K := K) h₁,← Tier.drop_fine (P := P) (K := K) (T := T) h₂,
      ← Tier.drop_sub]
    rfl
  rw [he,s.report.vector_sub (Tier.drop_local hr h₁) (Tier.drop_local h₃ h₂)]
  rfl

theorem single (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k →
      ∃ d > (0:ℝ), ∃ A > (0:ℝ),
    ∀ {B X F C : Type} [Fintype B] [Fintype X] [Fintype F] [Fintype C]
      [Nonempty B] [Nonempty X] [Nonempty F] [Nonempty C] [MeasurableSpace B] [MeasurableSingletonClass B]
      [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
      {L : ℕ} {p : Letters B} {O : Sensor B 0 L} {P : Sensor F 0 L} {D : Sensor X 0 L}
      {K : F → Law C} {T : C → B → ℝ} {a : X → F} {c : X → C} {b : X → B} {δ : ℝ}
      (s : Stair ν p P K O (fun z => T z.2) κ δ) (hh : Homogeneous p),
      δ ≤ δ₀ → Tier.Under (coarse P K) O T → Grade D P K T a c b →
      Journey s.report hh D b (2*k) d A (fee ν P K a c) P (coarse P K) a c (through K T) T := by
  obtain ⟨δ₁,hδ₁,hrise⟩ := Tier.rise hν
  obtain ⟨δ₂,hδ₂,hdiff⟩ := difference_moment hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun κ hκ hκ' k hk => ?_⟩
  obtain ⟨d,hd,U,hU,hrise⟩ := hrise κ hκ hκ' k hk
  obtain ⟨H,hH,t,ht,hdiff⟩ := hdiff κ hκ hκ' (2*k) (by omega)
  have h₀ : 0 < 1-exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hd]))
  let A := U + U*(1-exp (-d))⁻¹ + U*exp (d*4) + H
  have hA : 0 < A := by positivity
  have hUA : U ≤ A := by
    unfold A
    refine le_trans ?_ (le_add_of_nonneg_right hH.le)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_right (by positivity)
  let e := min d t
  have hed : e ≤ d := min_le_left _ _
  have het : e ≤ t := min_le_right _ _
  refine ⟨e,lt_min hd ht,A,hA,?_⟩
  intro B X F C _ _ _ _ _ _ _ _ _ _ _ _ _ _ L p O P D K T a c b δ s hh hδ hr hg
  obtain ⟨Z,W,hZ,hN,hW,hw⟩ := hrise s hh (hδ.trans (min_le_left _ _))
  refine ⟨fee_pays ν P K a c,Z+W,⟨Z,W,rfl,hZ.mono hed hUA,hW.mono hed hUA,?_⟩,
    hw.congr (observed_sub s hr)⟩
  intro n hn
  have hk' : 1 ≤ 2*k := by omega
  have hs := hdiff s.fine s.rough hn (fun i hi =>
    (s.small n (by omega) i hi).trans (hδ.trans (min_le_right _ _)))
  have hp := projected s hg hk' hn (by positivity : 0 ≤ H*exp (-(t*n))) hs
  have he : NormLE p (2*k) (U*exp (-(d*((n-4:ℕ):ℝ))))
      (lo s.report.entries_pos n Z - lo s.report.entries_pos n (exch s (domain n))) := by
    rw [← map_sub]
    exact lp_localize s.report.entries_pos hk' (box n) (hN (n-4))
  have hsum := lp_add hk' (lp_add hk' (hZ.tail (by omega) hd n) he) hp
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at hsum
  refine ⟨hsum.1,hsum.2.trans ?_⟩
  have hde := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hed (Nat.cast_nonneg n)))
  have hte := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right het (Nat.cast_nonneg n)))
  have hn' : exp (-(d*((n-4:ℕ):ℝ))) = exp (d*4)*exp (-(d*n)) := by
    rw [← Real.exp_add,Nat.cast_sub (by omega : 4 ≤ n)]
    push_cast
    exact congrArg exp (by ring)
  rw [hn',← mul_assoc U (exp _)]
  unfold A
  rw [add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add
    ((mul_le_mul_of_nonneg_left hde (by positivity : 0 ≤ U*(1-exp (-d))⁻¹)).trans
      (le_add_of_nonneg_left (by positivity)))
    (mul_le_mul_of_nonneg_left hde (by positivity))) (mul_le_mul_of_nonneg_left hte hH.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
