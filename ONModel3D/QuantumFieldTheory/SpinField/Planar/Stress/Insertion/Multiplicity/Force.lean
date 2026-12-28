module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law.Definition

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Converting charge laws on the radial representative to exact shell
integrals with a fixed chart on the derivative support. -/

open Stress.Visible.Spin
open WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {V : Family (Space G Δ)}
    {T W : Family (Primary G Δ 3)} {a b i j : Fin 3}

open WardFlux.Single

variable {n : ℕ} {x : Point 2} {y : Config 2 n} {g : RealTest} {r : ℝ}

private theorem apart (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (magnify r (x,y) i)) :
    Function.Injective (Fin.cons x y) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
  rintro ⟨i,hi⟩
  have hu := hd i
  rw [magnify] at hu
  norm_num [hi,radius] at hu

theorem active_entry (V : Family (Space G Δ)) (l : Fin n → Fin 2)
    (y : Config 2 n) (a b : Fin 3) (x : Point 2) :
    entry (active G Δ V) l y a b x = evaluate G Δ l x y (V a b) :=
  active_single V a b l x y

theorem weak_of_covariance (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) : WeakDivergence G Δ (values T) := by
  intro m l y hy g hg r hr hd b
  have hh : ContDiff ℝ ∞ ⇑g := g.smooth _
  have hk : Killing (fun _ => axis (d := 2) b) := by
    intro z
    exact ⟨0,by simp [jac]⟩
  have h := (active_fields hc hb hT).local_zero l contDiff_const hk hh hg
    (fun _ hx => apart hy (hd _ hx))
  rw [localCharge] at h
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : current (active G Δ (values T)) l y (fun _ => axis b) a x =
      evaluate G Δ l x y (values T a b) := by
    simp [current,active_entry,axis,Pi.single_apply,mul_ite]
  rw [he,wardPartial_apply]
  by_cases hx : x ∈ tsupport ⇑g
  · exact congrArg (· * fderiv ℝ g x (axis a))
      (evaluate_eq hc hb (T a b).property.1 l (apart hy (hd _ hx)) hr (hd _ hx)).symm
  rw [fderiv_of_notMem_tsupport ℝ hx]
  simp

theorem rigid_of_charge (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (T : Family (Primary G Δ 3))
    (hz : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective y →
      ∀ g : RealTest, HasCompactSupport ⇑g → (∀ i, ∀ᶠ x in 𝓝 (y i), g x = g (y i)) →
      ∀ R : Tensor, R.transpose = -R → ∀ v : Point 2,
        localCharge (active G Δ (values T)) l y (fun x => R.mulVec x + v) g = 0) :
    RigidZero G Δ (values T) := by
  intro m l y hy g hg hf R hR v r hr hd
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (hz l y hy g hg hf R hR v)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [current,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [active_entry,Pi.add_apply]
  have ht : fderiv ℝ g x (axis a) = wardPartial ℝ a g x := (wardPartial_apply a g x).symm
  rw [ht]
  by_cases h : wardPartial ℝ a g x = 0
  · rw [h,mul_zero,mul_zero]
  exact congrArg (fun u => u * (R.mulVec x b + v b) * wardPartial ℝ a g x)
    (evaluate_eq hc hb (T a b).property.1 l (apart hy (hd x a h)) hr (hd x a h)).symm

theorem killing_rigid {R : Tensor} (hR : R.transpose = -R) (v : Point 2) :
    Killing (fun x => R.mulVec x + v) := by
  have he (z : Point 2) (a b : Fin 3) :
      jac (fun x => R.mulVec x + v) z a b = R a b := by
    let L : Point 2 →L[ℝ] ℝ := ∑ i : Fin 3, R a i • ContinuousLinearMap.proj i
    have hv : (fun x => (R.mulVec x + v) a) = fun x => L x + v a := by
      funext x
      simp [Matrix.mulVec,dotProduct,L]
    rw [jac,hv,(L.hasFDerivAt.add_const (v a)).fderiv]
    simp [L,axis,Pi.single_apply,mul_ite]
  intro z
  refine ⟨0, fun a b => ?_⟩
  have hh : R b a = -R a b := congrFun (congrFun hR a) b
  rw [he,he,hh,add_neg_cancel,ite_self]

theorem rigid_of_law (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (T : Family (Primary G Δ 3)) (hl : LocalLaw (active G Δ (values T)) 0 Δ) :
    RigidZero G Δ (values T) := by
  apply rigid_of_charge hc hb T
  intro m l y hy g hg hf R hR v
  have hm : ContDiff ℝ ∞ (fun x => R.mulVec x + v) := by
    refine contDiff_pi.mpr fun i => ?_
    simp only [Pi.add_apply,Matrix.mulVec,dotProduct]
    fun_prop
  rw [hl l hy hm (killing_rigid hR v) (g.smooth _) hg (c := fun i => g (y i)) hf]
  have hz : (0 : Kernel 2) m l = (fun _ => 0) := rfl
  rw [hz]
  simp [localAction]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
