module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Monomial
import Mathlib.Tactic.LinearCombination

/-! The longitudinal field, the two source types and the four-variable
bond factor in independent external coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι : Type} [DecidableEq ι] {x y h X Y : ι} {a b c : ℝ}

def longField (x y : ι) (a b : ℝ) : Poly ι :=
  monomial {x} a + monomial {y} b

def posSource (x y h : ι) (c : ℝ) : Poly ι :=
  longField x y 1 1 + monomial {h} c

def negSource (x y h : ι) (c : ℝ) : Poly ι :=
  monomial {h,x} 1 + monomial {h,y} 1 + monomial {x,y} c

def bond (x y X Y : ι) (a b c : ℝ) : Poly ι :=
  monomial {x,X} a + monomial {y,Y} a +
    (monomial {x,Y} b + monomial {X,y} b) +
      (monomial {x,y} c + monomial {X,Y} c)

structure Four (x y X Y : ι) : Prop where
  xy : x ≠ y
  xX : x ≠ X
  xY : x ≠ Y
  yX : y ≠ X
  yY : y ≠ Y
  XY : X ≠ Y

structure Triangle (a b c : ℝ) : Prop where
  first : 0 ≤ a
  second : 0 ≤ b
  third : 0 ≤ c
  first_le : a ≤ b+c
  second_le : b ≤ a+c
  third_le : c ≤ a+b

theorem Triangle.sign_form (ht : Triangle a b c) (u v U V : ℝ) (h : u+v+U+V = 0) :
    2 * (a*(u*U) + a*(v*V) + (b*(u*V) + b*(U*v)) + (c*(u*v) + c*(U*V))) ≤ 0 := by
  have hz : (u+v+U+V)^2 = 0 := by rw [h]; norm_num
  linear_combination ((u-v+U-V)^2/4) * ht.first_le + ((u-v-U+V)^2/4) * ht.second_le +
    ((u+v-U-V)^2/4) * ht.third_le + ((a+b+c)/4) * hz

theorem longField_supported (x y : ι) (a b : ℝ) : Supported {x,y} (longField x y a b) :=
  (monomial_supported (by simp) _).add (monomial_supported (by simp) _)

theorem posSource_supported (x y h : ι) (c : ℝ) : Supported {x,y,h} (posSource x y h c) :=
  ((longField_supported x y 1 1).mono (by simp [Finset.insert_subset_iff])).add
    (monomial_supported (by simp) _)

theorem negSource_supported (x y h : ι) (c : ℝ) : Supported {x,y,h} (negSource x y h c) := by
  refine ((monomial_supported ?_ _).add (monomial_supported ?_ _)).add (monomial_supported ?_ _)
  all_goals simp [Finset.insert_subset_iff]

theorem bond_supported (x y X Y : ι) (a b c : ℝ) :
    Supported {x,y,X,Y} (bond x y X Y a b c) := by
  refine (((monomial_supported ?_ _).add (monomial_supported ?_ _)).add
    ((monomial_supported ?_ _).add (monomial_supported ?_ _))).add
      ((monomial_supported ?_ _).add (monomial_supported ?_ _))
  all_goals simp [Finset.insert_subset_iff]

def position (x : ι) : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj x

variable [Fintype ι]

theorem longField_regular (x y : ι) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Regular 1 (longField x y a b) :=
  regular_low (add_nonneg (monomial_nonneg ha _) (monomial_nonneg hb _))
    ((monomial_degree (Finset.card_singleton x) _).add
      (monomial_degree (Finset.card_singleton y) _)) le_rfl

theorem posSource_regular (x y h : ι) (hc : 0 ≤ c) : Regular 1 (posSource x y h c) :=
  regular_low (add_nonneg (longField_regular x y zero_le_one zero_le_one).nonneg
    (monomial_nonneg hc _))
    ((longField_regular x y zero_le_one zero_le_one).degree.add
      (monomial_degree (Finset.card_singleton h) _)) le_rfl

theorem negSource_regular (hxy : x ≠ y) (hhx : h ≠ x) (hhy : h ≠ y)
    (hc : 0 ≤ c) : Regular 2 (negSource x y h c) := by
  have hd : Degree 2 (negSource x y h c) :=
    ((monomial_degree (Finset.card_pair hhx) _).add
      (monomial_degree (Finset.card_pair hhy) _)).add (monomial_degree (Finset.card_pair hxy) _)
  apply regular_two (w := negSource x y h c) (add_nonneg (add_nonneg (monomial_nonneg zero_le_one _)
    (monomial_nonneg zero_le_one _)) (monomial_nonneg hc _)) hd
  apply onePositive_of_kernel (hess_symm _) (position x + position y)
  intro z hz
  change z x + z y = 0 at hz
  rw [hd.hess_two]
  simp only [negSource,value_add,value_monomial,Finset.prod_pair hhx,Finset.prod_pair hhy,
    Finset.prod_pair hxy]
  rw [show z y = -z x by linarith]
  linear_combination 2 * c * (neg_nonpos.mpr (sq_nonneg (z x)))

theorem bond_regular (hf : Four x y X Y) (ht : Triangle a b c) :
    Regular 2 (bond x y X Y a b c) := by
  have hd : Degree 2 (bond x y X Y a b c) :=
    (((monomial_degree (Finset.card_pair hf.xX) _).add
      (monomial_degree (Finset.card_pair hf.yY) _)).add
        ((monomial_degree (Finset.card_pair hf.xY) _).add
          (monomial_degree (Finset.card_pair hf.yX.symm) _))).add
            ((monomial_degree (Finset.card_pair hf.xy) _).add
              (monomial_degree (Finset.card_pair hf.XY) _))
  have hn : 0 ≤ bond x y X Y a b c :=
    add_nonneg (add_nonneg (add_nonneg (monomial_nonneg ht.first _) (monomial_nonneg ht.first _))
      (add_nonneg (monomial_nonneg ht.second _) (monomial_nonneg ht.second _)))
        (add_nonneg (monomial_nonneg ht.third _) (monomial_nonneg ht.third _))
  apply regular_two hn hd
  apply onePositive_of_kernel (hess_symm _)
    (position x + position y + position X + position Y)
  intro z hz
  rw [hd.hess_two]
  simp only [bond,value_add,value_monomial,Finset.prod_pair hf.xX,Finset.prod_pair hf.yY,
    Finset.prod_pair hf.xY,Finset.prod_pair hf.yX.symm,Finset.prod_pair hf.xy,Finset.prod_pair hf.XY]
  exact ht.sign_form _ _ _ _ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
