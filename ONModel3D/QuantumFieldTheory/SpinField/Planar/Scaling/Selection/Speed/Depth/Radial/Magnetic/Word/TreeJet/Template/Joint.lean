module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Menu
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare a closed row with the fixed real expectation of its exterior template acting on the interior jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {S : Finset Site} {U : Set Site}
    {k n : ℕ} {r q δ ε η M K H : ℝ}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction}

theorem joint_fare (T : Kernel (↥S → A) J) (P : Kernel (↥S → A) I) (f : I → Direction)
    (a : J → Direction) (ha : ∀ j, testNorm k r (a j) ≤ K) :
    Q.fare (T.join P) k r (fun b => a b.1*f b.2) ≤ K * Q.fare P k r f := by
  rw [Model.fare,Fintype.sum_prod_type,sum_comm,Model.fare,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Q.right T P i,sum_mul,mul_sum]
  refine sum_le_sum fun j _ => ?_
  exact (mul_le_mul_of_nonneg_left ((map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right (ha j) (apply_nonneg ..))) (Q.charge_nonneg ..)).trans_eq
    (mul_left_comm ..)

theorem based (T : Kernel (↥S → A) J) (P : Kernel (↥S → A) I) (f : I → Direction)
    (g : J → ℝ) (hg : ∀ j, |g j| ≤ K) :
    testNorm k r (Q.mean (T.join P) (fun b => C (g b.1)*f b.2)) ≤ K * Q.fare P k r f :=
  (Q.fare_mean ..).trans (joint_fare T P f (C ∘ g) fun j => by
    simpa only [Function.comp_apply,testNorm,radius_C,realNorm_eq] using hg j)

theorem principal (h : Q.Faithful (T.join P) k r δ η) (hd : 0 ≤ δ)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (f : I → Direction) (hf : ∀ i, testNorm k r (f i) ≤ M)
    (a : J → Direction) (g : J → ℝ) (ha : ∀ j, testNorm k r (a j) ≤ K)
    (he : ∀ j, testNorm k r (a j - C (g j)) ≤ ε) :
    testNorm k r (Q.law (report T a * report P f) -
      Q.mean (T.join P) (fun b => C (g b.1)*f b.2)) ≤
      (δ*K+ε)*Q.fare P k r f + η*(K*M) := by
  let W := T.join P
  let A' := fun b : J × I => a b.1*f b.2
  let G := fun b : J × I => C (g b.1)*f b.2
  let E := fun j => a j-C (g j)
  have hh := h A' _ (mul_nonneg hK hM) (fun b =>
    (map_mul_le_mul _ _ _).trans (mul_le_mul (ha _) (hf _) (apply_nonneg ..) hK))
  have hm : Q.mean W A' - Q.mean W G = Q.mean W (fun b => E b.1 * f b.2) := by
    simp only [Model.mean,A',G,E,sub_mul,mul_sub,sum_sub_distrib]
  rw [report_mul,← sub_add_sub_cancel _ (Q.mean W A')]
  refine (map_add_le_add _ _ _).trans ?_
  rw [hm]
  refine (add_le_add (hh.trans (add_le_add (mul_le_mul_of_nonneg_left
      (joint_fare T P f a ha) hd) le_rfl))
    ((Q.fare_mean ..).trans (joint_fare T P f E he))).trans_eq ?_
  ring

namespace Menu
variable {L : Menu (↥S → A)}

theorem Bound.exterior (h : L.Bound k r ε K H) (f : I → Direction) :
    testNorm k r (L.exterior Q P f) ≤ H*(K*Q.fare P k r f) := by
  unfold Menu.exterior
  have hk := zero_le_one.trans h.cap
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ => ?_)
    (h.weight (mul_nonneg hk (Q.fare_nonneg ..))))
  exact (map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_left
    (based (L.p i) P f (L.g i) (h.scalar i)) (apply_nonneg ..))

theorem value_mul (L : Menu (↥S → A)) (Q : Model (↥S → A))
    (Y : (↥S → A) → Direction) :
    Q.law (L.value * Y) =
      ∑ i, C (L.w i) * Q.law (report (L.p i) (L.f i) * Y) := by
  simp only [Model.law,value,sum_mul,Finset.sum_apply,Pi.mul_apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

theorem Bound.principal (h : L.Bound k r ε K H)
    (hs : ∀ i, Q.Faithful ((L.p i).join P) k r δ η) (hd : 0 ≤ δ)
    (he : 0 ≤ ε) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (f : I → Direction) (hf : ∀ i, testNorm k r (f i) ≤ M) :
    testNorm k r (Q.law (L.value * report P f) - L.exterior Q P f) ≤
      H*((δ*K+ε)*Q.fare P k r f + η*(K*M)) := by
  have hk := zero_le_one.trans h.cap
  have hp := Q.fare_nonneg P k r f
  rw [value_mul,Menu.exterior,← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ => ?_) (h.weight (by positivity)))
  rw [← mul_sub]
  exact (map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_left
    (TreeJet.principal (hs i) hd hk hM f hf (L.f i) (L.g i) (h.price i) (h.change i))
    (apply_nonneg ..))

end Menu

namespace Menu
variable {L : Menu (↥S → A)}

theorem Bound.compare (h : L.Bound k r ε K H)
    (hs : ∀ i, Q.Faithful ((L.p i).join P) k r δ η)
    (hl : ∀ i, Located (L.p i) Uᶜ)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hη : 0 ≤ η)
    {X : (↥S → A) → Direction} {c l : ℝ} {v : Direction}
    (hp : Prediction Q k r U P X f M c)
    (hc : testNorm k r (v - Q.law (L.value * X)) ≤ l) :
    testNorm k r (v - L.exterior Q P f) ≤
      l + (c*(H*K)+H*((δ*K+ε)*Q.fare P k r f + η*(K*M))) := by
  have ht := hp.link.test disjoint_compl_right (h.guard hl)
  rw [mul_comm X,mul_comm (report P f)] at ht
  rw [← sub_add_sub_cancel v (Q.law (L.value * X)),
    ← sub_add_sub_cancel (Q.law (L.value * X)) (Q.law (L.value * report P f))]
  exact (map_add_le_add _ _ _).trans (add_le_add hc
    ((map_add_le_add _ _ _).trans (add_le_add ht
      (h.principal hs hd he hη hp.link.left.nonneg f hp.bound))))

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
