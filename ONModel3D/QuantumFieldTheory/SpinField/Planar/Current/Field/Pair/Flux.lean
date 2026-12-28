module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Departure
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Rotor
import Mathlib.Algebra.BigOperators.Pi

/-! The replicas have precisely two conservation constraints, on the
sum and difference orientations. The field endpoint is not constrained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open FixedCenter.Large.Plane (charge)
open NonGaussian.Bridge.Orientation (AtSite leg evaluation_single)
open scoped Classical

variable {V E : Type} [DecidableEq V] (R : Rotor V E)

def edge (x : V) : E ⊕ V → ℤ :=
  Sum.elim (fun e => leg x (R.u e) - leg x (R.v e)) (leg x)

theorem single (x : V) (z : Circle) (e : E ⊕ V) :
    charge R.u R.v e (Pi.mulSingle x z) = z ^ edge R x e := by
  cases e with
  | inl e =>
    change evaluation (R.u e) (Pi.mulSingle x z) / evaluation (R.v e) (Pi.mulSingle x z) =
      z ^ (leg x (R.u e) - leg x (R.v e))
    rw [evaluation_single,evaluation_single,zpow_sub,div_eq_mul_inv]
  | inr y => exact evaluation_single x y z

variable [Fintype V] [Fintype E]

def current (m : Arrow (E ⊕ V) → ℕ) (x : V) : ℤ :=
  ∑ e, edge R x e * ((m (e,true):ℤ) - m (e,false))

private theorem product {I : Type} (s : Finset I) (f : I → ℤ) (z : Circle) :
    ∏ i ∈ s, z ^ f i = z ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,zpow_zero]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]

theorem power (m : Arrow (E ⊕ V) → ℕ) (x : V) (z : Circle) :
    monomial (direction (charge R.u R.v)) m (Pi.mulSingle x z) = z ^ current R m x := by
  rw [monomial_apply,Fintype.prod_prod_type,current,← product]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool]
  change (charge R.u R.v e (Pi.mulSingle x z)) ^ m (e,true) *
    ((charge R.u R.v e (Pi.mulSingle x z))⁻¹) ^ m (e,false) = _
  rw [single,zpow_mul,zpow_natCast_sub_natCast,div_eq_mul_inv,inv_pow]

theorem insert_iff (m : Arrow (E ⊕ V) → ℕ) (A : V → ℤ) :
    integerCharge A * monomial (direction (charge R.u R.v)) m = 1 ↔
      ∀ x, A x + current R m x = 0 := by
  have hs (x : V) : AtSite x (integerCharge A * monomial (direction (charge R.u R.v)) m)
      (A x + current R m x) := by
    intro z
    change integerCharge A (Pi.mulSingle x z) *
      monomial (direction (charge R.u R.v)) m (Pi.mulSingle x z) = _
    rw [integerCharge_mulSingle,power,zpow_add]
  constructor
  · exact fun he x => AtSite.zero _ _ _ (hs x) he
  intro ht
  apply DFunLike.ext
  intro y
  change (integerCharge A * monomial (direction (charge R.u R.v)) m) y = 1
  rw [← Finset.univ_prod_mulSingle y,map_prod]
  exact Finset.prod_eq_one fun x _ => by rw [hs x,ht,zpow_zero]

variable {n : E ⊕ V → ℕ}

def flux (a : Bits n) (x : V) : ℤ := ∑ e, edge R x e * ∑ i, sign (a ⟨e,i⟩)

theorem sum_flux (a d : Bits n) (x : V) :
    let u := number (E ⊕ V) ⟨n,a,d⟩
    flux R a x = current R (readCounts .red u) x + current R (readCounts .blue u) x := by
  intro u
  rw [flux,current,current,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_add]
  exact congrArg (edge R x e * ·) (sum_A (u e).2)

theorem diff_flux (a d : Bits n) (x : V) :
    let u := number (E ⊕ V) ⟨n,a,d⟩
    flux R d x = current R (readCounts .red u) x - current R (readCounts .blue u) x := by
  intro u
  rw [flux,current,current,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_sub]
  exact congrArg (edge R x e * ·) (sum_D (u e).2)

def accepts (A : V → ℤ) (a : Bits n) : Prop := ∀ x, A x + flux R a x = 0

theorem selected_iff (A B : V → ℤ) (a d : Bits n) :
    selected (charge R.u R.v) (integerCharge A) (integerCharge B)
      (number (E ⊕ V) ⟨n,a,d⟩) ↔
      accepts R (A+B) a ∧ accepts R (A-B) d := by
  rw [selected,insert_iff,insert_iff,accepts,accepts]
  simp only [Pi.add_apply,Pi.sub_apply,sum_flux R a d,diff_flux R a d]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun x => by linarith only [h₁ x,h₂ x],fun x => by linarith only [h₁ x,h₂ x]⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨fun x => by linarith only [h₁ x,h₂ x],fun x => by linarith only [h₁ x,h₂ x]⟩

def copies (n : E ⊕ V → ℕ) (A : V → ℤ) : ℝ :=
  ∑ a : Bits n, if accepts R A a then 1 else 0

def weight (n : E ⊕ V → ℕ) := atom (charge R.u R.v) R.rate n

omit [DecidableEq V] in
theorem weight_nonneg (n : E ⊕ V → ℕ) : 0 ≤ weight R n := atom_nonneg _ R.rate_nonneg n

theorem sum_copies (n : E ⊕ V → ℕ) (A B : V → ℤ) :
    (∑ t : Bits n × Bits n,
      numbered (charge R.u R.v) R.rate (integerCharge A) (integerCharge B)
        (number (E ⊕ V) ⟨n,t⟩)) =
      weight R n * (copies R n (A+B) * copies R n (A-B)) := by
  rw [Fintype.sum_prod_type,copies,copies,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [numbered,selected_iff]
  by_cases ha : accepts R (A+B) a
  · by_cases hd : accepts R (A-B) d
    · rw [ite_eq_left ⟨ha,hd⟩,ite_eq_left ha,ite_eq_left hd,one_mul,mul_one]
      rfl
    simp [hd]
  simp [ha]

theorem replica (A B : V → ℤ) :
    HasSum (fun n : E ⊕ V → ℕ =>
      weight R n * (copies R n (A+B) * copies R n (A-B)))
      (R.read (integerCharge A) * R.read (integerCharge B)) := by
  have ht := (number (E ⊕ V)).hasSum_iff.mpr
    (hasSum_numbered (charge R.u R.v) R.rate_nonneg (integerCharge A) (integerCharge B))
  apply ht.sigma
  intro n
  rw [← sum_copies R n A B]
  exact hasSum_fintype _

theorem copies_nonneg (n : E ⊕ V → ℕ) (A : V → ℤ) : 0 ≤ copies R n A :=
  Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem vacuum :
    HasSum (fun n : E ⊕ V → ℕ => weight R n * (copies R n 0 * copies R n 0)) 1 := by
  simpa only [zero_add,sub_zero,show integerCharge (0 : V → ℤ) = 1 by simp [integerCharge],
    Rotor.read,XY.fourier_one,one_mul] using replica R 0 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
