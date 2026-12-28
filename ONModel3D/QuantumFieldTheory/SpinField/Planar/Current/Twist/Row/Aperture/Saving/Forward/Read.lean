module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Support

/-! Put every transferred label back into the residual sector. The
exterior labels, including both new exits, keep unit radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open NonGaussian Bridge Bridge.Arm Bridge.Sector
open Label.Moment (bundle bundle_pos bundle_charge bundle_unit)
open StatisticalMechanics.PhaseDiagram XY XY.Current
open scoped ENNReal

variable {I E : Type} {D : I → Prop} {p q : I → ℝ}
    {Z W U V : I × I} {T A B L N : List I}

def External (D : I → Prop) (A : List I) : Prop := ∀ i ∈ A, ¬D i

theorem External.cons {x : I} (hx : ¬D x) (h : External D A) : External D (x::A) :=
  List.forall_mem_cons.mpr ⟨hx,h⟩

theorem External.unit (h : External D A) (hp : Kept D 1 p) : ∀ i ∈ A, p i = 1 :=
  fun i hi => hp.2.2 i (h i hi)

structure Layout (D : I → Prop) (T A B L N : List I) : Prop where
  balance : Balanced T A B L N
  target : External D T
  positive : External D A
  negative : External D B
  labels : External D L

variable [DecidableEq I]

theorem External.absent (h : External D A) (i : I) (hi : D i) : bundle A i = 0 :=
  Nat.eq_zero_of_not_pos fun he => h i (bundle_pos he) hi

theorem bundle_pair (Z : I × I) : bundle [Z.1,Z.2] = pair Z := by
  simp only [bundle, Occupation.unit, pair, add_zero]

theorem bundle_ends (U V : I × I) : bundle (ends U V) = pair U + pair V := by
  simp only [ends, bundle, Occupation.unit, pair, add_zero, add_assoc]

variable [Fintype I] [Fintype E] (g : Bridge.Graph I E)

theorem tips_charge (Z : I × I) : monomial evaluation (pair Z) = tips Z := by
  rw [← bundle_pair, bundle_charge, labels_cons, labels_cons, labels_nil, mul_one]
  rfl

theorem tips_unit (hp : Kept D 1 p) (hz : Out D Z) :
    ratePower (Real.sqrt ∘ p) (pair Z) = 1 := by
  rw [← bundle_pair]
  exact bundle_unit _ (External.unit (D := D)
    (External.cons hz.1 (External.cons hz.2 (by simp [External]))) hp)

def term (A B : List I) (Z : I × I) (p : I → ℝ) :=
  read g p (bundle A + pair Z) (bundle B)

def issue (T A B : List I) (i : I × I) (Z W : I × I) (p q : I → ℝ) :=
  term g [i.1,i.2] T Z p * term g A (i.1::i.2::B) W q

theorem term_eq (hA : External D A) (hB : External D B)
    (hz : Out D Z) (hp : Kept D 1 p) :
    term g A B Z p = ENNReal.ofReal (kernel g p (output Z A B)) := by
  unfold term read kernel output
  rw [residual_eq,ratePower_add,bundle_unit _ (hA.unit hp),tips_unit hp hz,
    bundle_unit _ (hB.unit hp),one_mul,one_mul,one_mul,monomial_mul,
    bundle_charge,bundle_charge,tips_charge,mul_comm (labels A)]

theorem term_one (A B : List I) (Z : I × I) :
    term g A B Z 1 = ENNReal.ofReal (kernel g 1 (output Z A B)) := by
  unfold term read kernel output
  rw [residual_one,Graph.weaken_one,monomial_mul,bundle_charge,bundle_charge,tips_charge,
    mul_comm (labels A)]

theorem read_joint (h : External D (ends U V)) (hz : Out D Z)
    (hw : Out D W) (hp : Kept D 1 p) :
    read g p (pair Z + pair W) (pair U + pair V) =
      ENNReal.ofReal (kernel g p (joint Z W (ends U V))) := by
  unfold read kernel joint
  rw [← bundle_ends U V,residual_eq,ratePower_add,tips_unit hp hz,tips_unit hp hw,
    bundle_unit _ (h.unit hp),one_mul,one_mul,one_mul,monomial_mul,bundle_charge,
    tips_charge,tips_charge]

theorem issue_eq {i : I × I} (h : Layout D T A B L N) (hi : i ∈ choices L)
    (hz : Out D Z) (hw : Out D W) (hp : Kept D 1 p) (hq : Kept D 1 q) :
    issue g T A B i Z W p q =
      ENNReal.ofReal (kernel g p (output Z [i.1,i.2] T) *
        kernel g q (output W A (i.1::i.2::B))) := by
  obtain ⟨R,hr⟩ := choice_perm hi
  have h₁ := h.labels i.1 (hr.mem_iff.mpr (by simp))
  have h₂ := h.labels i.2 (hr.mem_iff.mpr (by simp))
  have hpair : External D [i.1,i.2] :=
    External.cons h₁ (External.cons h₂ (by simp [External]))
  rw [issue, term_eq g hpair h.target hz hp,term_eq g h.positive
    (External.cons h₁ (External.cons h₂ h.negative)) hw hq,
    ENNReal.ofReal_mul (nonneg g _ _)]

theorem pointwise {c : ℝ} (h : Layout D (ends U V) A B L N)
    (hd : ∀ r, Kept D 1 r → c ≤ kernel g r (labels A / labels B))
    (hz : Out D Z) (hw : Out D W) (hp : Kept D 1 p) (hq : Kept D 1 q) :
    ENNReal.ofReal c * read g (p*q) (pair Z + pair W) (pair U + pair V) ≤
      ∑ j : Fin (choices L).length, issue g (ends U V) A B ((choices L).get j) Z W p q := by
  have hh := split g h.balance hp.1 hp.2.1 hq.1 hq.2.1 Z W
  rw [both_eq] at hh
  rw [read_joint g h.target hz hw (hp.mul hq),mul_comm,← ENNReal.ofReal_mul (nonneg g _ _)]
  refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (hd _ (hp.mul hq)) (nonneg g (p*q) (joint Z W (ends U V)))).trans hh)).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (nonneg g _ _) (nonneg g _ _))]
  exact Finset.sum_congr rfl fun j _ => (issue_eq g h (List.get_mem ..) hz hw hp hq).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
