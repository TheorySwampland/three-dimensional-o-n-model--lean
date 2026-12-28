module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Channel

/-! Compatibility of the true reverse matrices. Refining a coarse
box refines its fine support too. Summing over the extra reports
uses the private product law. Summing the fine pattern uses the
orthogonal cylinder averages in the correlated input law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open Reference Finset MeasureTheory
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Tests A E} {D : Tests A F}
    {p q : Letters A} {b : ℕ} {S T : Finset Site}

namespace Sample

variable (Q : Sample B q)

theorem weighted_average (S : Finset Site) (x : ↥S → A) (f : E) :
    entries q S x * Q.average S x f = ⟪Q.embed (B.word S x),Q.embed f⟫ := by
  rw [Q.word]
  exact mul_inv_cancel_left₀ (Q.positive S x).ne' _

theorem marginal (h : S ⊆ T) (x : ↥S → A) (f : E) :
    (∑ y : ↥T → A with project h y = x, entries q T y * Q.average T y f) =
      entries q S x * Q.average S x f := by
  simp_rw [Q.weighted_average]
  rw [B.split S T h x,map_sum,sum_inner]

end Sample

namespace Reverse

variable (K : Channel b A)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem support (h : S ⊆ T) : K.support S ⊆ K.support T := by
  intro x hx
  obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨y,h hy,hx⟩

theorem given (z : Site → A) (S : Finset Site) (x : ↥S → A) :
    (K.sensor.given z).real (event S x) =
      (K.block S ((K.support S).restrict z)).mass x := by
  change (K.sensor.given z (cylinder S {x})).toReal = _
  rw [Sensor.given_cylinder,ENNReal.toReal_ofReal]
  · rfl
  exact prod_nonneg fun i _ => ((K.sensor.read z i).positive _).le

variable [Nonempty A]

theorem block_marginal (h : S ⊆ T) (x : ↥S → A) (z : ↥(K.support T) → A) :
    (∑ y : ↥T → A with project h y = x, (K.block T z).mass y) =
      (K.block S (project (support K h) z)).mass x := by
  let u (i : Site) : A := if hi : i ∈ K.support T then z ⟨i,hi⟩ else Classical.arbitrary A
  have ht : (K.support T).restrict (π := fun _ => A) u = z := by
    funext i
    exact dite_eq_left i.property
  have hs : (K.support S).restrict (π := fun _ => A) u = project (support K h) z :=
    congrArg (project (support K h)) ht
  have he := fiber (K.sensor.given u) h x
  simp_rw [given K,ht,hs] at he
  exact he

variable {K} (Q : Sample B q) (R : Sample D p)

include R in
theorem marginal (hk : K.push q = p) (h : S ⊆ T) (y : ↥S → A) (f : E) :
    (∑ z : ↥T → A with project h z = y, entries p T z * average K q T Q z f) =
      entries p S y * average K q S Q y f := by
  simp_rw [pair _ Q hk R]
  rw [sum_comm]
  have he (x : ↥(K.support T) → A) :
      (∑ z : ↥T → A with project h z = y, joint K q T x z * Q.average (K.support T) x f) =
        entries q (K.support T) x * Q.average (K.support T) x f *
          (K.block S (project (support K h) x)).mass y := by
    unfold joint
    rw [← sum_mul,← mul_sum,block_marginal K h]
    ring
  simp_rw [he]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := project (A := A) (support K h)) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [joint,mul_right_comm,← Q.marginal (support K h) x f,sum_mul]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

omit [Nonempty A] in
def box (K : Channel b A) (S : Finset Site) : E →L[ℝ] F :=
  ∑ y : ↥S → A, (average K q S Q y).smulRight (D.word S y)

omit [Nonempty A] in
theorem box_apply (K : Channel b A) (S : Finset Site) (f : E) :
    box (D := D) Q K S f = D.expand S (fun y => average K q S Q y f) := by
  rw [box,_root_.sum_apply]
  rfl

theorem compatible (hk : K.push q = p) (h : S ⊆ T) (y : ↥S → A) (f : E) :
    R.average S y (box (D := D) Q K T f) = average K q S Q y f := by
  apply mul_left_cancel₀ (R.positive S y).ne'
  rw [← R.marginal h,← marginal Q R hk h]
  refine sum_congr rfl fun z _ => ?_
  rw [box_apply,R.average_expand (show T ⊆ T from le_rfl)]
  rfl

theorem localize (hk : K.push q = p) (h : S ⊆ T) (f : E) :
    R.localize S (box (D := D) Q K T f) = box (D := D) Q K S f := by
  rw [Sample.localize_apply,Sample.projection,box_apply Q K S]
  simp_rw [compatible Q R hk h]

end Reverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
