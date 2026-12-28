module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Measured.Response
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Match a prescribed collection of finite marker readings by
testing the residuals of finite sums. At a fixed jet the number of
constraints is finite. A weak limit of their values is achieved by
a single finite sum, with no bound on the auxiliary coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Module Filter Terminal Measured
open UniqueCFT.Rigidity.Arc (Jet RealJet)
open scoped Topology

theorem realizes {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y] (T : X →ₗ[ℂ] Y) (w : ℕ → X) (y : Y)
    (h : ∀ L : Dual ℂ Y, Tendsto (fun s => L (T (w s))) atTop (𝓝 (L y))) :
    ∃ v, T v = y := by
  change y ∈ LinearMap.range T
  let S := LinearMap.range T
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  have he (s : ℕ) : S.mkQ (T (w s)) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr ⟨w s,rfl⟩
  have hl := h (L.comp S.mkQ)
  simp only [LinearMap.comp_apply,he,map_zero] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

namespace Stencil

variable {κ R ι : Type} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (ψ : R →ₐ[ℝ] RealJet n)

abbrev Weight (κ ι : Type) (n : ℕ) := κ →₀ Column ι n
abbrev Reading (ι : Type) (n : ℕ) :=
  (ι → ι → ℂ) × (ι → Column ι n) × Column ι n

def slot (v : κ → R) : Weight κ ι n →ₗ[ℂ] Column ι n :=
  Finsupp.lsum ℂ fun z => (ψ (v z)).val • (LinearMap.id : Module.End ℂ (Column ι n))

theorem slot_apply (v : κ → R) (w : Weight κ ι n) :
    slot ψ v w = ∑ z ∈ w.support, (ψ (v z)).val • w z := by
  simp only [slot,Finsupp.lsum_apply,Finsupp.sum,LinearMap.smul_apply,LinearMap.id_apply]

def readOut (w : Weight κ ι n) : (κ → R) →+ Column ι n where
  toFun v := slot ψ v w
  map_zero' := by
    rw [slot_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Pi.zero_apply,map_zero]
    exact zero_smul (Jet ℂ n) (w z)
  map_add' u v := by
    simp only [slot_apply,Pi.add_apply,map_add,Subalgebra.coe_add,add_smul,Finset.sum_add_distrib]

theorem readOut_smul (w : Weight κ ι n) (c : R) (v : κ → R) :
    readOut ψ w (c • v) = (ψ c).val • readOut ψ w v := by
  change slot ψ (c • v) w = (ψ c).val • slot ψ v w
  simp only [slot_apply,Pi.smul_apply,smul_eq_mul,map_mul,Subalgebra.coe_mul,mul_smul,
    Finset.smul_sum]

variable [Fintype ι] (V : ι → κ → R) (U : Module.End R (κ → R))
    (D : Operator ι n) (x : Column ι n)

def check : Weight κ ι n →ₗ[ℂ] Reading ι n :=
  (LinearMap.pi fun j => LinearMap.pi fun i =>
    (Jet.constant ℂ n).toLinearMap.comp ((LinearMap.proj i).comp (slot ψ (V j)))).prod
    ((LinearMap.pi fun j => slot ψ (U (V j) - V j) -
      ((evolution D).restrictScalars ℂ).comp (slot ψ (V j))).prod
        (∑ j, euler n (x j) • slot ψ (V j)))

variable [DecidableEq ι]

def goal (x : Column ι n) : Reading ι n :=
  (fun j i => if j = i then 1 else 0,0,fun i => euler n (x i))

def Fits : Prop :=
  ∃ w : ℕ → Weight κ ι n, ∀ L : Dual ℂ (Reading ι n),
    Tendsto (fun s => L (check ψ V U D x (w s))) atTop (𝓝 (L (goal x)))

theorem projected_of_fits (h : Fits ψ V U D x) :
    projected V U ψ D x := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,hv⟩ := realizes _ w _ hw
  refine ⟨readOut ψ v,readOut_smul ψ v,?_,?_,?_⟩
  · intro j i
    exact congrFun (congrFun (congrArg Prod.fst hv) j) i
  · intro j
    apply sub_eq_zero.mp
    exact congrFun (congrArg (Prod.fst ∘ Prod.snd) hv) j
  have he := congrArg (Prod.snd ∘ Prod.snd) hv
  change (∑ j, euler n (x j) • slot ψ (V j)) v = _ at he
  rw [LinearMap.sum_apply] at he
  exact he

end Stencil
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
