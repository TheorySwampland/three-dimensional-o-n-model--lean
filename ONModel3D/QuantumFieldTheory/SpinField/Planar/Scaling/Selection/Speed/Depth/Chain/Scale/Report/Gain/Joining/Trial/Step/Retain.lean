module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Trim

/-! One common retention criterion for the fine row densities and all clipped readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Joint

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ] [Fintype V] [Nonempty U] [MeasurableSpace U]
    {R' R L' L l : ℕ} {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {p : Letters U} {D B : ℝ}
    {t : Θ} {x w : Ω} {i : Site}

/-- One fine observation has more than twice its allowed density. -/
def flag (J : Joint Ω Θ U V R' R) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ) (p : Letters U) (D : ℝ) (l : ℕ) (i : Site) (x : Ω) : ℝ :=
  let f := slice i l ∘ J.X
  alarm (marginal J.θ T ξ f (f x)) (D * entries p (box l) (f x))

/-- Count all violations on a common trial, including clipped readings. -/
def violations (J : Joint Ω Θ U V R' R) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ) (p : Letters U) (D : ℝ) (L' L l : ℕ)
    (B : ℝ) (t : Θ) (x w : Ω) : ℝ :=
  (∑ j ∈ box (3*R'+2*L'), J.flag T ξ p D l j x) +
    ∑ i ∈ box (3*R+2*L), (overflow B (J.A t i x) + overflow B (J.A t i w))

def keep (J : Joint Ω Θ U V R' R) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ) (p : Letters U) (D : ℝ) (L' L l : ℕ)
    (B : ℝ) (t : Θ) (x w : Ω) : ℝ :=
  if J.violations T ξ p D L' L l B t x w < 1 then 1 else 0

theorem violations_nonneg : 0 ≤ J.violations T ξ p D L' L l B t x w :=
  add_nonneg (sum_nonneg fun _ _ => alarm_nonneg _ _)
    (sum_nonneg fun _ _ => add_nonneg (overflow_nonneg _ _) (overflow_nonneg _ _))

theorem keep_nonneg : 0 ≤ J.keep T ξ p D L' L l B t x w := ite_nonneg zero_le_one le_rfl

theorem keep_le : J.keep T ξ p D L' L l B t x w ≤ 1 := by
  unfold keep
  split
  · exact le_rfl
  exact zero_le_one

theorem within_density (hs : J.violations T ξ p D L' L l B t x w < 1) (hi : i ∈ box (3*R'+2*L')) :
    marginal J.θ T ξ (slice i l ∘ J.X) (slice i l (J.X x)) ≤
      2 * (D * entries p (box l) (slice i l (J.X x))) := by
  have he : J.flag T ξ p D l i x ≤ J.violations T ξ p D L' L l B t x w :=
    (single_le_sum (f := fun j => J.flag T ξ p D l j x) (fun _ _ => alarm_nonneg _ _) hi).trans
      (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => add_nonneg (overflow_nonneg _ _) (overflow_nonneg _ _)))
  have ht := he.trans_lt hs
  by_contra hn
  simp only [flag,Function.comp_apply,alarm,ite_eq_right hn,lt_self_iff_false] at ht

theorem uncut (hs : J.violations T ξ p D L' L l B t x w < 1) (hi : i ∈ box (3*R+2*L)) :
    |J.A t i x| ≤ B ∧ |J.A t i w| ≤ B := by
  let f := fun j => overflow B (J.A t j x) + overflow B (J.A t j w)
  have he : f i ≤ J.violations T ξ p D L' L l B t x w :=
    (single_le_sum (f := f)
      (fun _ _ => add_nonneg (overflow_nonneg _ _) (overflow_nonneg _ _)) hi).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => alarm_nonneg _ _))
  have hx : overflow B (J.A t i x) < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (overflow_nonneg _ _)) (he.trans_lt hs)
  have hw : overflow B (J.A t i w) < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (overflow_nonneg _ _)) (he.trans_lt hs)
  constructor
  · by_contra hn
    rw [overflow,ite_eq_right hn] at hx
    exact (lt_irrefl _) hx
  by_contra hn
  rw [overflow,ite_eq_right hn] at hw
  exact (lt_irrefl _) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Joint
end
