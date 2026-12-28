module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Row

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Passing between the tested spin-two identities and the infinitesimal
rotation action in the fixed primary space. -/

open Stress.Visible.Spin
open WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {V : Family (Space G Δ)}
    {T W : Family (Primary G Δ 3)} {a b i j : Fin 3}

def values (T : Family (Primary G Δ 3)) : Family (Space G Δ) :=
  fun i j => (T i j).val

theorem values_action (T : Family (Primary G Δ 3)) (i j a b : Fin 3) :
    (action T i j a b).val = Single.action (values T) a b i j := by
  simp only [action,Single.action,values,Submodule.coe_add,Submodule.coe_sub,
    apply_ite Subtype.val,Submodule.coe_zero]

theorem weak_primary (hw : Single.WeakTensor G Δ V)
    (he : ∀ a b, Eigen G Δ 3 (V a b)) (a b : Fin 3) :
    V a b ∈ Primary G Δ 3 := ⟨he a b,hw.P₀ a b⟩

theorem covariant_of_weak (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hs : ∀ i j, V i j = V j i) (hz : ∑ i, V i i = 0)
    (hw : Single.WeakTensor G Δ V) (he : ∀ a b, Eigen G Δ 3 (V a b)) :
    ∃ W, Covariant (angles hc hb 3) W ∧ values W = V := by
  let W := fun i j => (⟨V i j,weak_primary hw he i j⟩ : Primary G Δ 3)
  have hJ {i j : Fin 3} (hij : i ≠ j) (a b : Fin 3) :
      J hc hb 3 hij (W a b) = action W i j a b := by
    apply Subtype.ext
    apply inner_lift_ext
    intro p
    rw [J_test hc hb,values_action]
    exact hw.M₀ a b i j p
  refine ⟨W,⟨fun i j => Subtype.ext (hs i j),?_,hJ (by decide : (0:Fin 3) ≠ 1),
    hJ (by decide : (0:Fin 3) ≠ 2),hJ (by decide : (1:Fin 3) ≠ 2)⟩,rfl⟩
  apply Subtype.ext
  rw [Submodule.coe_sum,Submodule.coe_zero]
  exact hz

theorem covariant_J (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : Covariant (angles hc hb 3) T) (hij : i < j) (a b : Fin 3) :
    J hc hb 3 hij.ne (T a b) = action T i j a b := by
  have hp : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ht.X a b
  · exact ht.Y a b
  · exact ht.Z a b

theorem M_flip (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    {n : ℕ} (l : Fin n → Fin 2) (z : Config 2 n) (i j : Fin 3) :
    M G Δ l z i j = -M G Δ l z j i := by
  have he : Radial.angular z i j = -Radial.angular z j i := by
    funext k
    rw [Pi.neg_apply,Radial.angular,Radial.angular,neg_sub]
  rw [M,M,he,map_neg]

theorem action_flip (q : Family (Space G Δ)) (a b i j : Fin 3) :
    Single.action q a b i j = -Single.action q a b j i := by
  simp only [Single.action]
  abel

theorem weak_of_covariant (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : Covariant (angles hc hb 3) T) :
    Single.WeakTensor G Δ (values T) := by
  constructor
  · intro n l z hz a b
    have he := (T a b).property.1.weak hc hb (raw (hz.word l))
    rw [D₀,lin_raw,lift_raw,vector_eq_state] at he
    exact he
  · intro n l z hz a b i
    have he := (T a b).property.2 i (raw (hz.word l))
    rw [P₀,lin_raw] at he
    exact he
  intro n l z hz a b i j
  have he (i j : Fin 3) (hij : i < j) :
      ⟪(T a b).val,M G Δ l z i j⟫_ℝ =
        ⟪Single.action (values T) a b i j,state G Δ l z⟫_ℝ := by
    rw [← J_state hc hb hij.ne _ _ hz,covariant_J hc hb ht hij,values_action]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact he i j hij
  · have hm : Radial.angular z i i = 0 := by funext k; simp [Radial.angular]
    rw [M,hm,map_zero,inner_zero_right,Single.action,sub_self,sub_self,zero_add,inner_zero_left]
  · rw [M_flip,action_flip,inner_neg_right,inner_neg_left]
    exact congrArg Neg.neg (he j i hji)

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
