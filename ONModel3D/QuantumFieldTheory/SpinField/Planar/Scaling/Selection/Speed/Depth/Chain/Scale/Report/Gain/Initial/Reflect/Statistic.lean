module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Checked
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common symmetric statistic works in both the large box and
the thin ring. Only the finite group order enters the exceptional
pair mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset MeasureTheory Reference Carrier
open Carrier.Feedback (summed Modulo)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Meet.Reading (project)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {β : Group3 →* Equiv.Perm A} {m a : ℕ}

theorem checked_carry (hp : Tier.Symmetric β p) (hq : Tier.Symmetric β q)
    (g : Group3) (y : Word A m) :
    Clump.checked p q m (carryWord β g m y) ↔ Clump.checked p q m y := by
  unfold Clump.checked
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  rw [project_carry]
  have hb (z : Word A n) :
      z ∉ (Meet.Reading.record p q (box n)).bad (Real.log 2) ↔
        0 < entries p (box n) z ∧ 0 < entries q (box n) z ∧
          |Real.log (entries p (box n) z / entries q (box n) z)| ≤ Real.log 2 := by
    constructor
    · intro hz
      by_contra hn'
      exact hz (mem_filter.mpr ⟨mem_univ _, hn'⟩)
    intro hz hn'
    exact (mem_filter.mp hn').2 hz
  rw [hb, hb, hp.mass, hq.mass]

theorem average_checked (hp : Tier.Symmetric β p) (hq : Tier.Symmetric β q)
    (T : Word A m → ℝ) :
    ∑ x ∈ univ.filter (Clump.checked p q m), entries q (box m) x * |symmetrize β T x| ≤
      ∑ x ∈ univ.filter (Clump.checked p q m), entries q (box m) x * |T x| := by
  let Γ := univ.filter (Clump.checked p q m)
  let N := (Fintype.card Group3 : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hmean (g : Group3) :
      ∑ x ∈ Γ, entries q (box m) x * |T (carryWord β g m x)| =
        ∑ x ∈ Γ, entries q (box m) x * |T x| := by
    unfold Γ
    rw [sum_filter, sum_filter]
    refine Fintype.sum_equiv (carryWord β g m) _ _ fun x => ?_
    rw [checked_carry hp hq, hq.mass]
  have hcost (x : Word A m) :
      entries q (box m) x * |symmetrize β T x| ≤
        N⁻¹ * ∑ g, entries q (box m) x * |T (carryWord β g m x)| := by
    rw [← mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    change |N⁻¹ * ∑ g, T (carryWord β g m x)| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.mpr hn).le
  refine (sum_le_sum fun x (_ : x ∈ Γ) => hcost x).trans_eq ?_
  rw [← mul_sum, sum_comm]
  simp only [hmean, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hn.ne' _

variable [Nonempty A] {k M : ℕ} {f g w : ∀ l, Word A l → ℝ} {d D S : ℝ}

/-- The statistic is chosen before the geometry of the matched trial. -/
theorem statistic (hp : Tier.Symmetric β p) (hq : Tier.Symmetric β q)
    (hP : Homogeneous p) (hQ : Homogeneous q)
    (hp' : ∀ U x, 0 < entries p U x) (hq' : ∀ U x, 0 < entries q U x)
    (hm : a + 1 ≤ m) (hk : 1 ≤ k) (hd : 0 < d)
    (hv : Decays q (2*k) d D
      (Carrier.Relative.variation p q (Tier.average β f) (Tier.average β g)))
    (h : Modulo hQ k M d D (Carrier.Relative.variation p q (Tier.average β f) (Tier.average β g)) w)
    (hw : (∫ x, |summed q w x| ∂q.toMeasure) ≤ S) :
    ∃ T : Word A m → ℝ, (∀ g x, T (carryWord β g m x) = T x) ∧
      (∑ x ∈ univ.filter (Clump.checked p q m), entries q (box m) x * |T x|) ≤
        S + (1 + 2 * (M : ℝ)) * (D * Real.exp (-(d * (a + 1 : ℕ)))) ∧
      ∀ {r n R : ℕ} {D' θ ε ε' : ℝ}, r + a + 1 ≤ n → n + m ≤ R → 1 ≤ D' → 0 ≤ θ →
        Trial p f a m r n R ε → Trial q g a m r n R ε' →
        Signed p q m r n R D' θ (signedSum T n) (ε + ε')
          ((Fintype.card Group3 : ℝ)^2 * (D' * Real.exp θ * (ε + ε'))) := by
  obtain ⟨T,hT,hs⟩ := signed_statistic hQ hm hk hd hv h hw
  refine ⟨symmetrize β T, symmetrize_fixed T, (average_checked hp hq T).trans hT, ?_⟩
  intro r n R D' θ ε ε' hn hR hD hθ hf hg
  have h₁ := hf.signed hg hP hQ hp' hq' hR hD hθ
  have h₂ := hs hn (h₁.average_field hp hq hR (by omega))
  rw [pow_two, mul_assoc]
  exact h₂.symmetrize hp hq hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
