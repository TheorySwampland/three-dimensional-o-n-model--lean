module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Law
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Comparison
import Mathlib.MeasureTheory.Integral.Prod

/-! Neutral insertions on two independent XY replicas. The
half-sum and half-difference variables can be integrated as ordinary
circle coordinates. The signed weight in a synchronous test is the
same in the two factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Replica

open MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Four
open XY (Charge realTest imagTest re angleWeight)

abbrev Reading (I : Type) := C((I → Circle) × (I → Circle),ℝ)

variable {I J E : Type} {F G : Reading I}

def Square (F : Reading I) : Prop :=
  ∃ f : C(I → Circle,ℝ), ∀ x y, F (x/y,x*y) = f x * f y

theorem Square.mul (h : Square F) (h' : Square G) : Square (F*G) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  exact ⟨f*g,fun x y => by simp only [ContinuousMap.mul_apply,hf,hg]; ring⟩

theorem square_one : Square (1 : Reading I) := ⟨1,fun _ _ => by simp⟩

theorem square_product {ι : Type} (s : Finset ι) (w : ι → Reading I)
    (h : ∀ i ∈ s, Square (w i)) : Square (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using square_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- One half of the antisymmetric replica difference. -/
def difference (p : Charge I) : Reading I :=
  ⟨fun z => (realTest p 1 z.1 - realTest p 1 z.2) / 2,
    (((realTest p 1).continuous.comp continuous_fst).sub
      ((realTest p 1).continuous.comp continuous_snd)).div_const _⟩

theorem square_difference (p : Charge I) : Square (difference p) := by
  refine ⟨imagTest p 1,fun x y => ?_⟩
  have he := XY.insertion_pair p 1 x y
  rw [one_mul] at he
  change (realTest p 1 (x/y) - realTest p 1 (x*y))/2 = _
  rw [he]
  ring

variable [Fintype J]

def plus (p : J → Charge I) (a : J → ℝ) : Reading I :=
  ⟨fun z => ∑ j, a j * re (p j z.1 * p j z.2),
    continuous_finsetSum _ fun j _ => continuous_const.mul
      (XY.continuous_re.comp (((map_continuous (p j)).comp continuous_fst).mul
        ((map_continuous (p j)).comp continuous_snd)))⟩

def minus (p : J → Charge I) (a : J → ℝ) : Reading I :=
  ⟨fun z => ∑ j, a j * re (p j z.2 / p j z.1),
    continuous_finsetSum _ fun j _ => continuous_const.mul
      (XY.continuous_re.comp (((map_continuous (p j)).comp continuous_snd).div'
        ((map_continuous (p j)).comp continuous_fst)))⟩

def insert (p : J → Charge I) (a : J → ℝ) (t : ℝ) : Reading I :=
  (1 + t • plus p a) * (1 + t • minus p a)

theorem square_insert (p : J → Charge I) (a : J → ℝ) (t : ℝ) : Square (insert p a t) := by
  let f : C(I → Circle,ℝ) := ⟨fun x => ∑ j, a j * re (p j x * p j x),
    continuous_finsetSum _ fun j _ => continuous_const.mul
      (XY.continuous_re.comp ((map_continuous (p j)).mul (map_continuous (p j))))⟩
  refine ⟨1 + t • f,fun x y => ?_⟩
  have h₁ : plus p a (x/y,x*y) = f x := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_div,map_mul,show p j x / p j y * (p j x * p j y) = p j x * p j x by
      rw [mul_left_comm,div_mul_cancel]]
  have h₂ : minus p a (x/y,x*y) = f y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_div,map_mul,show p j x * p j y / (p j x / p j y) = p j y * p j y by
      rw [div_div_eq_mul_div,mul_assoc,mul_div_cancel_left]]
  simp only [insert,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,
    ContinuousMap.smul_apply,h₁,h₂]

theorem linear (p : J → Charge I) (a : J → ℝ) (x y : I → Circle) :
    plus p a (x,y) + minus p a (x,y) =
      2 * ∑ j, a j * realTest (p j) 1 x * realTest (p j) 1 y := by
  simp only [plus,minus,ContinuousMap.coe_mk,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [realTest,ContinuousMap.coe_mk,mul_one,XY.real_mul,XY.real_div]
  ring

variable [Fintype I] [Fintype E] (q : E → Charge I) {A : E → ℝ}

/-- Test the normalized product of the two original angle laws. -/
theorem Square.nonneg (h : Square F) (hA : 0 ≤ A) :
    0 ≤ ∫ z, F z ∂(Word.law q A).prod (Word.law q A) := by
  obtain ⟨f,hf⟩ := h
  let W := angleWeight q A 1
  let Z := XY.partition q A 1
  let K := fun z : (I → Circle) × (I → Circle) => F z * (W z.1 * W z.2)
  have hW : Continuous W := XY.continuous_angleWeight ..
  have hK : Continuous K := F.continuous.mul
    ((hW.comp continuous_fst).mul (hW.comp continuous_snd))
  have hZ : 0 ≤ Z := (XY.partition_pos ..).le
  have he (x : I → Circle) :
      (∫ y, F (x,y) ∂Word.law q A) * W x = (∫ y, K (x,y) ∂XY.product I) / Z := by
    rw [Word.integral_law,XY.angleAverage,div_mul_eq_mul_div,← integral_mul_const]
    refine congrArg (· / Z) (integral_congr_ae (.of_forall fun y => ?_))
    change F (x,y) * W y * W x = F (x,y) * (W x * W y)
    ring
  rw [integral_prod _ (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Word.integral_law,XY.angleAverage]
  change 0 ≤ (∫ x, (∫ y, F (x,y) ∂Word.law q A) * W x ∂XY.product I) / Z
  simp_rw [he]
  rw [integral_div,← XY.integral_doubleAngles hK]
  refine div_nonneg (div_nonneg ?_ hZ) hZ
  have hw (x y : I → Circle) : W (x/y) * W (x*y) =
      Real.exp (∑ i, XY.feature q A A 1 i x * XY.feature q A A 1 i y) := by
    simpa only [one_mul] using XY.weight_pair (A := A) (B := A) q hA (fun _ => le_rfl) 1 x y
  simpa only [K,hw,hf,ReflectionKernel.integral,one_mul] using
    ReflectionKernel.integral_nonneg (XY.product I) zero_le_one (XY.feature q A A 1) f


/-- A nonnegative mixture of signed two-replica readings. Factors
within each summand use the same labels on both sides of the
half-angle transformation. -/
structure Table (I : Type) where
  size : ℕ
  cost : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ cost i
  row : Fin size → Reading I
  square : ∀ i, Square (row i)

def Table.read (T : Table I) : Reading I := ∑ i, T.cost i • T.row i

def Table.joint (T U : Table I) (q : E → Charge I) (A : E → ℝ) : ℝ :=
  ∫ z, T.read z * U.read z ∂(Word.law q A).prod (Word.law q A)

theorem Table.joint_nonneg (T U : Table I) (hA : 0 ≤ A) : 0 ≤ T.joint U q A := by
  let μ := (Word.law q A).prod (Word.law q A)
  have hi i j : Integrable
      (fun z => T.cost i * T.row i z * (U.cost j * U.row j z)) μ :=
    ((continuous_const.mul (T.row i).continuous).mul
      (continuous_const.mul (U.row j).continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  simp only [joint,read,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_nonneg fun j _ => ?_
  simp_rw [mul_mul_mul_comm (T.cost i) _ (U.cost j),integral_const_mul]
  exact mul_nonneg (mul_nonneg (T.nonneg i) (U.nonneg j))
    (Square.nonneg (q := q) ((T.square i).mul (U.square j)) hA)

open NonGaussian.Bridge (freeGraph)
open NonGaussian.Threshold (betaChi_pos)

def pairing {Λ : Finset Site} (U V : Table ↥Λ) : ℝ :=
  let g := freeGraph betaChi_pos.le Λ
  U.joint V g.charge g.coupling

theorem pairing_nonneg {Λ : Finset Site} (U V : Table ↥Λ) : 0 ≤ pairing U V :=
  Table.joint_nonneg (q := (freeGraph betaChi_pos.le Λ).charge) U V
    (freeGraph betaChi_pos.le Λ).nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Replica
end
