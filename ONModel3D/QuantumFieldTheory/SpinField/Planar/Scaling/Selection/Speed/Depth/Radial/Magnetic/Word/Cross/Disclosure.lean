module

public import UniqueCFT.Lattice.Report.Law

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Switch

/-! Disclose an arbitrary further observation made from the
outer data and the common record. The same bound for conditional
exchange holds after this disclosure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open WordJet.Shield
open UniqueCFT.Report (Law)
open Finset
open scoped Classical

variable {B U V Z : Type} [Fintype B] [Fintype U] [Fintype V] [Fintype Z]
    {q r : B × U × V → ℝ} (P : B → V → Law Z) {δ : ℝ}

abbrev Bundle (B U V Z : Type) := (B × U × V) × Z

def extend (q : B × U × V → ℝ) (x : Bundle B U V Z) :=
  q x.1 * (P x.1.1 x.1.2.2).mass x.2

def label (x : Bundle B U V Z) := (x.1.1,x.2)

def exchange (x y : Bundle B U V Z) : Bundle B U V Z :=
  (Ring.swap x.1 y.1,x.2)

theorem switch : Switch (univ : Finset (Bundle B U V Z)) label exchange :=
  ⟨fun _ _ _ _ => mem_univ _,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem variation :
    ∑ x, |extend P q x - extend P r x| = ∑ y, |q y - r y| := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [extend,← sub_mul,abs_mul,abs_of_pos ((P _ _).positive _),← mul_sum,
    Law.total,mul_one]

private theorem pos {P : Prop} [Decidable P] (h : P) (x : ℝ) : (if P then x else 0) = x :=
  ite_eq_left h

private theorem neg {P : Prop} [Decidable P] (h : ¬ P) (x y : ℝ) :
    (if P then x else 0) = (if P then y else 0) := by
  rw [ite_eq_right h,ite_eq_right h]

theorem extended_mass (he : ∀ b v, ∑ u, q (b,u,v) = ∑ u, r (b,u,v))
    (x : Bundle B U V Z) :
    mass univ (extend P q) label x = mass univ (extend P r) label x := by
  rw [mass,mass,sum_filter,sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,label,extend]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : (b,z) = (x.1.1,x.2)
  · have hs := congrArg (· * (P b v).mass z) (he b v)
    rw [sum_mul,sum_mul] at hs
    refine Eq.trans (sum_congr rfl fun _ _ => ?_) (hs.trans (sum_congr rfl fun _ _ => ?_))
    · exact @pos _ (Classical.propDecidable _) h _
    exact (@pos _ (Classical.propDecidable _) h _).symm
  refine sum_congr rfl fun _ _ => ?_
  exact @neg _ (Classical.propDecidable _) h _ _

theorem disclosure (hq : ∀ y, 0 ≤ q y) (hr : ∀ y, 0 ≤ r y)
    (he : ∀ b v, ∑ u, q (b,u,v) = ∑ u, r (b,u,v))
    (hp : Preserved univ Prod.fst Ring.swap r)
    (hd : ∑ y, |q y - r y| ≤ δ) : mix univ (extend P q) label exchange (4*δ) := by
  have h : Preserved univ label exchange (extend P r) := by
    intro x _ y _ hx
    unfold extend exchange
    rw [mul_mul_mul_comm,hp _ (mem_univ _) _ (mem_univ _) (show x.1.1 = y.1.1 from (Prod.mk.inj hx).1),mul_mul_mul_comm]
    rfl
  exact switch.mix h (fun _ _ => mul_nonneg (hq _) (Law.positive ..).le)
    (fun _ _ => mul_nonneg (hr _) (Law.positive ..).le)
    (fun x _ => extended_mass P he x) ((variation P).trans_le hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
