module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Area.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A comparison of pairs on the same ring gives a two-sided
inequality for every event of the inner word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset MeasureTheory Reference Meet
open Meet.Reading (project fiber)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {r R : ℕ} {t η E s B : ℝ}

/-- A common-ring comparison of the two full log likelihoods. -/
def Compares (p q : Letters A) (r R : ℕ) (D η E : ℝ) : Prop :=
  Crosses (entries p (box R)) (entries q (box R))
    (project (S := box R \ box r) sdiff_subset) D
    (fun x => Real.log (entries p (box R) x / entries q (box R) x)) η E

omit [MeasurableSingletonClass A] in
theorem Compares.swap {D : ℝ} (h : Compares p q r R D η E) :
    Compares q p r R D η E := by
  have h' := Crosses.swap h
  simp_rw [← Real.log_inv, inv_div] at h'
  exact h'

private theorem sum_inter {X Y : Type*} [Fintype X] (p : X → ℝ) (r : X → Y)
    (U : Set X) (O : Set Y) :
    (∑ x ∈ univ.filter (· ∈ U) with r x ∈ O, p x) = ∑ x with x ∈ U ∩ r ⁻¹' O, p x := by
  rw [filter_filter]
  exact sum_congr (filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl

private theorem exchange_mass {X Y : Type*} [Fintype X] (p q : X → ℝ) (P Q : Y → ℝ)
    (r : X → Y) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hP : ∀ y, 0 < P y) (hQ : ∀ y, 0 < Q y)
    (hf : ∀ y, ∑ x with r x = y, p x = P y) (hg : ∀ y, ∑ x with r x = y, q x = Q y)
    (h : Crosses p q r 2 (fun x => Real.log (p x / q x)) η E)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (U : Set X) :
    ∑ x with x ∈ U, p x ≤ Real.exp (η+t) * ∑ x with x ∈ U, q x +
      (∑ x with x ∈ U ∩ r ⁻¹' {y | t / 4 < |contrast (P y) (Q y)|}, p x + E) := by
  let O := {y | t / 4 < |contrast (P y) (Q y)|}
  have hd : Real.exp t ≤ 2 :=
    (Real.exp_le_exp.mpr ht').trans ((exp_half zero_le_one le_rfl).trans_eq one_add_one_eq_two)
  have ho (y : Y) (hy : y ∉ O) : ∑ x with r x = y, p x ≤ Real.exp t * Q y := by
    have hb : |contrast (P y) (Q y)| ≤ t / 4 := le_of_not_gt hy
    rw [hf, ← div_le_iff₀ (hQ y), ← Real.log_le_iff_le_exp (div_pos (hP y) (hQ y))]
    exact (le_abs_self _).trans (log_of_contrast (add_pos (hP y) (hQ y)) ht
      (by linarith only [ht']) hb).2.2
  have he := Crosses.exchange (O := O) hp hq hQ hg ht hd ho h (univ.filter (· ∈ U))
  rw [sum_inter] at he
  exact he

private theorem sum_fixed {X : Type*} [Fintype X] (f : X → ℝ) (P : X → Prop)
    (i j : DecidablePred P) :
    (∑ x ∈ @Finset.filter X P i univ, f x) = ∑ x ∈ @Finset.filter X P j univ, f x := by
  rw [Subsingleton.elim i j]

private theorem common_table {W T : Finset Site} (hw : W ⊆ T) (U : Set (↥T → A))
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (h : Crosses (entries p T) (entries q T) (project hw) 2
      (fun x => Real.log (entries p T x / entries q T x)) η E)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    chance p T U ≤ Real.exp (η+t) * chance q T U +
      (chance p T (U ∩ project hw ⁻¹' {y | t/4 < |contrast (entries p W y) (entries q W y)|}) + E) := by
  have he := exchange_mass (E := E) (η := η) (t := t)
    (entries p T) (entries q T) (entries p W)
    (entries q W) (project hw) (hp T) (hq T) (hp W) (hq W)
  have hf : ∑ x with x ∈ U ∩ project hw ⁻¹' {y | t/4 < |contrast (entries p W y) (entries q W y)|},
      entries p T x =
      chance p T (U ∩ project hw ⁻¹' {y | t/4 < |contrast (entries p W y) (entries q W y)|}) := by
    unfold chance
    exact sum_fixed _ _ _ _
  unfold chance
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (le_of_eq hf) le_rfl))
  refine he ?_ ?_ h ht ht' U
  · intro y
    refine Eq.trans ?_ (fiber p.toMeasure hw y)
    exact sum_fixed _ _ _ _
  intro y
  refine Eq.trans ?_ (fiber q.toMeasure hw y)
  exact sum_fixed _ _ _ _

theorem Compares.side (h : Compares p q r R 2 η E)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hr : box r ⊆ box R) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (hs : η + t ≤ s) (hb : E ≤ B) (Γ : Set (Word A r)) :
    chance p (box r) Γ ≤ Real.exp s * chance q (box r) Γ +
      (chance p (box R) ({y | project hr y ∈ Γ} ∩ ringEvent p q r R (t / 4)) + B) := by
  let W := box R \ box r
  have hw : W ⊆ box R := sdiff_subset
  let U := {x | project hr x ∈ Γ}
  have he := common_table hw U hp hq h ht ht'
  rw [← chance_pull p hr, ← chance_pull q hr]
  have hrO : ringEvent p q r R (t/4) =
      project hw ⁻¹' {y | t/4 < |contrast (entries p W y) (entries q W y)|} := rfl
  rw [hrO]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs)
    (chance_nonneg q U)) (add_le_add le_rfl hb))

theorem Compares.thin (h : Compares p q r R 2 η E)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hr : box r ⊆ box R) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (hs : η + t ≤ s) (hb : E ≤ B) :
    Thin p q r R (ringEvent p q r R (t / 4)) s B := by
  refine ⟨hr, ringEvent_reads _ _ _ _ _, h.side hp hq hr ht ht' hs hb, ?_⟩
  rw [ringEvent_symm]
  exact h.swap.side hq hp hr ht ht' hs hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
