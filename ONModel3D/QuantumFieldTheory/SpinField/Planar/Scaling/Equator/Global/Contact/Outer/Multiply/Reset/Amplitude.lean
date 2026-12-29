module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sum
import Mathlib.Tactic.Ring

/-! The regularized two-sided candidate on a fixed ring and exterior
record has squared norm at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Finset Matrix Redraw

variable {X Y U V Z I J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype Z]
    [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J]

def ringWeight (p : Matrix ((X × U) × (Y × V)) Z ℝ) (u : U) (v : V) (z : Z) :=
  ∑ x, ∑ y, p ((x,u),(y,v)) z

def labelProbability (p : Matrix ((X × U) × (Y × V)) Z ℝ)
    (a : X × U → I) (b : Y × V → J) (u : U) (v : V) (z : Z) (i : I) (j : J) :=
  Label.labels a b p ((i,u),(j,v)) z / ringWeight p u v z

def pairedAmplitude (p : Matrix ((X × U) × (Y × V)) Z ℝ)
    (a : X × U → I) (b : Y × V → J) (r : ℝ) (u : U) (v : V) (z : Z) (x : X) (y : Y) :=
  Real.sqrt (conditional (Label.left p) u x) *
    Real.sqrt (conditional (Label.right p) v y) *
    Real.sqrt (labelProbability p a b u v z (a (x,u)) (b (y,v))) /
    Real.sqrt (labelMass (Label.left p) a u (a (x,u)) + r) /
    Real.sqrt (labelMass (Label.right p) b v (b (y,v)) + r)

def regularized (p : Matrix ((X × U) × (Y × V)) Z ℝ)
    (a : X × U → I) (b : Y × V → J) (r : ℝ) :
    Matrix ((X × U) × (Y × V)) Z ℝ :=
  Channel.reconstructedDensity a b
    (regularColumn (Label.left p) a r) (regularColumn (Label.right p) b r) (Label.labels a b p)

variable {p : Matrix ((X × U) × (Y × V)) Z ℝ}

omit [Fintype U] [Fintype V] [Fintype Z] [DecidableEq U] [DecidableEq V] in
theorem ringWeight_nonneg (hp : ∀ w z, 0 ≤ p w z) (u : U) (v : V) (z : Z) :
    0 ≤ ringWeight p u v z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _ _

omit [Fintype Z] in
theorem labelProbability_nonneg (hp : ∀ w z, 0 ≤ p w z)
    (a : X × U → I) (b : Y × V → J) (u : U) (v : V) (z : Z) (i : I) (j : J) :
    0 ≤ labelProbability p a b u v z i j :=
  div_nonneg (Label.table_nonneg _ _ hp _ _) (ringWeight_nonneg hp _ _ _)

omit [Fintype Z] in
private theorem label_slice (a : X × U → I) (b : Y × V → J)
    (u : U) (v : V) (z : Z) (i : I) (j : J) :
    Label.labels a b p ((i,u),(j,v)) z =
      ∑ x ∈ fiber (fun x => a (x,u)) i, ∑ y ∈ fiber (fun y => b (y,v)) j, p ((x,u),(y,v)) z := by
  have hf : fiber (Prod.map (Label.tag a) (Label.tag b)) ((i,u),(j,v)) =
      fiber (Label.tag a) (i,u) ×ˢ fiber (Label.tag b) (j,v) := by
    ext w
    simp only [mem_fiber,Finset.mem_product,Prod.ext_iff]
    rfl
  change (∑ w ∈ fiber (Prod.map (Label.tag a) (Label.tag b)) ((i,u),(j,v)), p w z) = _
  rw [hf,sum_product]
  change mass (Label.tag a) (fun x => ∑ y ∈ fiber (Label.tag b) (j,v), p (x,y) z) (i,u) = _
  rw [Label.mass_tag,← sum_filter]
  refine sum_congr rfl fun x _ => ?_
  change mass (Label.tag b) (fun y => p ((x,u),y) z) (j,v) = _
  rw [Label.mass_tag,← sum_filter]
  rfl

variable [Fintype I] [Fintype J]

omit [Fintype Z] in
private theorem sum_labels_ring (a : X × U → I) (b : Y × V → J) (u : U) (v : V) (z : Z) :
    (∑ i, ∑ j, Label.labels a b p ((i,u),(j,v)) z) = ringWeight p u v z := by
  simp only [label_slice]
  have h (i : I) :
      (∑ j, ∑ x ∈ fiber (fun x => a (x,u)) i, ∑ y ∈ fiber (fun y => b (y,v)) j,
        p ((x,u),(y,v)) z) = ∑ x ∈ fiber (fun x => a (x,u)) i, ∑ y, p ((x,u),(y,v)) z := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_fiberwise univ (fun y => b (y,v)) (fun y => p ((x,u),(y,v)) z)
  simp only [h]
  exact sum_fiberwise univ (fun x => a (x,u)) (fun x => ∑ y, p ((x,u),(y,v)) z)

omit [Fintype Z] in
theorem labelProbability_total (a : X × U → I) (b : Y × V → J) (u : U) (v : V) (z : Z) :
    (∑ i, ∑ j, labelProbability p a b u v z i j) ≤ 1 := by
  simp only [labelProbability,← sum_div,sum_labels_ring]
  by_cases he : ringWeight p u v z = 0
  · rw [he,zero_div]
    exact zero_le_one
  exact (div_self he).le

omit [Fintype Z] in
private theorem ringWeight_mul_labelProbability (hp : ∀ w z, 0 ≤ p w z)
    (a : X × U → I) (b : Y × V → J) (u : U) (v : V) (z : Z) (i : I) (j : J) :
    ringWeight p u v z * labelProbability p a b u v z i j = Label.labels a b p ((i,u),(j,v)) z := by
  unfold labelProbability
  by_cases he : ringWeight p u v z = 0
  · have hn : Label.labels a b p ((i,u),(j,v)) z ≤ ringWeight p u v z :=
      (single_le_sum (fun j' _ => Label.table_nonneg _ _ hp ((i,u),(j',v)) z) (mem_univ j)).trans
        ((single_le_sum (fun i' _ => sum_nonneg fun j' _ =>
          Label.table_nonneg _ _ hp ((i',u),(j',v)) z) (mem_univ i)).trans_eq
          (sum_labels_ring a b u v z))
    rw [he,zero_mul,le_antisymm (hn.trans_eq he) (Label.table_nonneg _ _ hp _ _)]
  rw [mul_comm,div_mul_cancel₀ _ he]

omit [Fintype I] [Fintype J] in
theorem pairedAmplitude_sq (hp : ∀ w z, 0 ≤ p w z)
    (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r)
    (u : U) (v : V) (z : Z) (x : X) (y : Y) :
    (pairedAmplitude p a b r u v z x y)^2 =
      regularColumn (Label.left p) a r u x (a (x,u)) *
      regularColumn (Label.right p) b r v y (b (y,v)) *
      labelProbability p a b u v z (a (x,u)) (b (y,v)) := by
  have hA := labelMass_nonneg (Label.left_nonneg hp) a u (a (x,u))
  have hB := labelMass_nonneg (Label.right_nonneg hp) b v (b (y,v))
  simp only [pairedAmplitude,div_pow,mul_pow,
    Real.sq_sqrt (conditional_nonneg (Label.left_nonneg hp) u x),
    Real.sq_sqrt (conditional_nonneg (Label.right_nonneg hp) v y),
    Real.sq_sqrt (labelProbability_nonneg hp a b u v z _ _),
    Real.sq_sqrt (add_nonneg hA hr.le),Real.sq_sqrt (add_nonneg hB hr.le),
    regularColumn,Matrix.of_apply,ite_true]
  ring

theorem pairedAmplitude_norm_sq_le (hp : ∀ w z, 0 ≤ p w z)
    (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r) (u : U) (v : V) (z : Z) :
    (∑ x, ∑ y, (pairedAmplitude p a b r u v z x y)^2) ≤ 1 := by
  simp_rw [pairedAmplitude_sq hp a b hr]
  rw [sum_label_factors (fun x => a (x,u)) (fun y => b (y,v))
      (regularColumn (Label.left p) a r u) (regularColumn (Label.right p) b r v)
      (labelProbability p a b u v z)
      (regularColumn_support _ a r u) (regularColumn_support _ b r v)]
  simp_rw [sum_regularColumn]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (labelProbability_total (p := p) a b u v z)
  refine mul_le_of_le_one_left (labelProbability_nonneg hp a b u v z i j) ?_
  exact (mul_le_mul_of_nonneg_right (labelMass_ratio_le_one (Label.left_nonneg hp) a hr u i)
    (labelMass_ratio_nonneg (Label.right_nonneg hp) b hr v j)).trans
    ((one_mul _).le.trans (labelMass_ratio_le_one (Label.right_nonneg hp) b hr v j))

theorem sqrt_regularized (hp : ∀ w z, 0 ≤ p w z)
    (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r)
    (u : U) (v : V) (z : Z) (x : X) (y : Y) :
    Real.sqrt (regularized p a b r ((x,u),(y,v)) z) =
      Real.sqrt (ringWeight p u v z) * pairedAmplitude p a b r u v z x y := by
  let H := pairedAmplitude p a b r u v z x y
  have hH : 0 ≤ H := div_nonneg (div_nonneg (mul_nonneg (mul_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  change _ = Real.sqrt (ringWeight p u v z) * H
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hH),mul_pow,
    Real.sq_sqrt (ringWeight_nonneg hp _ _ _)]
  change _ = Real.sqrt (ringWeight p u v z * (pairedAmplitude p a b r u v z x y)^2)
  rw [pairedAmplitude_sq hp a b hr]
  congr 1
  change _ * _ * Label.labels a b p ((a (x,u),u),(b (y,v),v)) z = _
  rw [← ringWeight_mul_labelProbability hp a b u v z (a (x,u)) (b (y,v))]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
