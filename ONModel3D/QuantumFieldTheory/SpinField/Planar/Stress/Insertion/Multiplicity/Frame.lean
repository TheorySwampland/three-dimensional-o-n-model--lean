module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Givens
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Smooth

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! All orthogonal frames act on the radial matrix element by
the usual two-index tensor law. The negative determinant case uses
inversion evenness of the local probe. -/

open Stress.Visible.Spin
open Real Matrix

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ}
    {T : Family (Primary G Δ 3)} {i j : Fin 3} {n : ℕ} {z : Config 2 n}

variable {Q R : Tensor} {x : Point 2} {y : Config 2 n} {r s : ℝ}

theorem Carries.mul (hQ : Carries T Q) (hR : Carries T R)
    (hr : R.transpose * R = 1) : Carries T (Q * R) := by
  intro n l z hz A
  have he : (Q * R).mulVec ∘ z = Q.mulVec ∘ (R.mulVec ∘ z) := by
    funext k
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,mulVec_mulVec]
  have ha : Q * R * A * (Q * R).transpose = Q * (R * A * R.transpose) * Q.transpose := by
    simp only [transpose_mul,Matrix.mul_assoc]
  rw [he,ha,hQ l _ (hz.spatial hr),hR l _ hz]

theorem carries_negative (T : Family (Primary G Δ 3))
    (hn : ∀ a b, Neutral (T a b).val) : Carries T (-1) := by
  intro n l z hz A
  have he : (-1:Tensor).mulVec ∘ z = (-1:ℝ) • z := by
    funext i
    simp [Matrix.neg_mulVec,Matrix.one_mulVec]
  have hs : (-1:Tensor) * A * (-1:Tensor).transpose = A := by simp
  rw [he,hs]
  simp only [polarize,values,sum_inner,real_inner_smul_left]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_
  have h₁ := (hn a b l).2.2 z hz (by rw [neg_one_smul];exact good_neg hz)
  rw [one_mul] at h₁
  exact h₁.symm

theorem carries_frame (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (hn : ∀ a b, Neutral (T a b).val)
    (hQ : Q.transpose * Q = 1) : Carries T Q := by
  have hg : Generated Q := generated hQ
  clear hQ
  induction hg with
  | one =>
    intro n l z hz A
    have he : (1:Tensor).mulVec ∘ z = z := funext fun i => one_mulVec _
    rw [he,transpose_one,one_mul,mul_one]
  | negative => exact carries_negative _ hn
  | turn h t => exact carries_plane hc hb hT h t
  | mul _ hR iQ iR => exact iQ.mul iR hR.orthogonal

theorem polarize_eigen (T : Family (Primary G Δ 3)) (A : Tensor) :
    Eigen G Δ 3 (polarize (values T) A) := by
  intro t ht
  simp only [polarize,values,map_sum,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [(T i j).property.1 t ht,smul_comm]

theorem frame_injective (hQ : Q.transpose * Q = 1) : Function.Injective Q.mulVec :=
  (show Function.LeftInverse Q.transpose.mulVec Q.mulVec from fun v => by
    rw [mulVec_mulVec,hQ,one_mulVec]).injective

theorem frame_good (hQ : Q.transpose * Q = 1)
    (hd : ∀ k, 1 < radius (y k)) :
    ∀ k, 1 < radius ((Q.mulVec ∘ y) k) := by
  intro k
  rw [Function.comp_apply,Geometry.radius_mulVec hQ]
  exact hd _

theorem size_frame (Δ : ℝ) (hQ : Q.transpose * Q = 1) (z : Config 2 n) :
    size Δ (Q.mulVec ∘ z) = size Δ z :=
  Finset.prod_congr rfl fun i _ => by rw [Function.comp_apply,Geometry.radius_mulVec hQ]

theorem evaluate_frame (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (hn : ∀ a b, Neutral (T a b).val)
    (l : Fin n → Fin 2) (hxy : Function.Injective (Fin.cons x y))
    (hQ : Q.transpose * Q = 1) (hs : 0 < s) (b : Point 2) (A : Tensor) :
    evaluate G Δ l (s • Q.mulVec x + b) (fun i => s • Q.mulVec (y i) + b)
      (polarize (values T) (Q*A*Q.transpose)) =
    s^(-((n:ℝ)*Δ + 3)) * evaluate G Δ l x y (polarize (values T) A) := by
  obtain ⟨r,hr,hd⟩ := has_scale hxy
  let f := fun p => s • Q.mulVec p + b
  have hi : Function.Injective f := fun _ _ e =>
    frame_injective hQ (smul_right_injective _ hs.ne' (add_right_cancel e))
  have hy : Function.Injective (Fin.cons (f x) (f ∘ y)) := by
    rw [← Fin.comp_cons]
    exact hi.comp hxy
  have hm : magnify (r/s) (f x,f ∘ y) = Q.mulVec ∘ magnify r (x,y) := by
    funext k
    change (r/s) • (s • Q.mulVec (y k) + b - (s • Q.mulVec x + b)) =
      Q.mulVec (r • (y k - x))
    rw [add_sub_add_right_eq_sub,← smul_sub,smul_smul,div_mul_cancel₀ _ hs.ne',
      mulVec_smul,mulVec_sub]
  have hh : ∀ k, 1 < radius (magnify (r/s) (f x,f ∘ y) k) := by
    rw [hm]
    exact frame_good hQ hd
  have hz : Good (inversion ∘ magnify r (x,y)) :=
    (external l (magnify_injective (p := (x,y)) hr (Fin.cons_injective_iff.mp hxy).2) hd).good
  have ha : inversion ∘ Q.mulVec ∘ magnify r (x,y) =
      Q.mulVec ∘ inversion ∘ magnify r (x,y) := funext fun k => inv_spatial hQ _
  have he := evaluate_formula hc hb (polarize_eigen T (Q*A*Q.transpose)) l
    (p := (f x,f ∘ y)) hy (div_pos hr hs) hh
  rw [hm,ha,size_frame Δ hQ,carries_frame hc hb hT hn hQ l _ hz A] at he
  refine he.trans ?_
  have ht := evaluate_formula hc hb (polarize_eigen T A) l (p := (x,y)) hxy hr hd
  dsimp only at ht
  rw [ht,Real.div_rpow hr.le hs.le,Real.rpow_neg hs.le]
  ring

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
