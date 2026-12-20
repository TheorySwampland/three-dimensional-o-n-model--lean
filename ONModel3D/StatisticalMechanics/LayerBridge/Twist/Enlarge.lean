module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Pin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Adjoining auxiliary angles leaves the original pinned coordinates in
the first summand, os/vector/bridge.md, lines 54–59, and ising-ii/prism/joint.md,
lines 79–97. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I K : Type}

def liftCharge (K : Type) (q : XY.Charge I) : XY.Charge (I ⊕ K) :=
  q.comp
    { toFun := fun z => z ∘ Sum.inl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_apply (Sum.inl i : I ⊕ K) }

theorem liftCharge_apply (K : Type) (q : XY.Charge I) (z : I ⊕ K → Circle) :
    liftCharge K q z = q (z ∘ Sum.inl) := rfl

def enlarge (K : Type) (S : Finset I) : Finset (I ⊕ K) :=
  S.map Function.Embedding.inl

@[simp] theorem mem_enlarge_inl (S : Finset I) (i : I) :
    Sum.inl i ∈ enlarge K S ↔ i ∈ S :=
  Finset.mem_map' Function.Embedding.inl

@[simp] theorem notMem_enlarge_inr (S : Finset I) (k : K) :
    Sum.inr k ∉ enlarge K S := by
  simp [enlarge, Finset.mem_map]

theorem integral_sum [Fintype I] [Fintype K] (F : (I ⊕ K → Circle) → ℝ) (hF : Continuous F) :
    (∫ z, F z ∂XY.product (I ⊕ K)) =
      ∫ a : K → Circle, ∫ b : I → Circle, F (Sum.elim b a) ∂XY.product I ∂XY.product K := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ K => Circle)).symm
  have hp : MeasurePreserving e ((XY.product I).prod (XY.product K)) (XY.product (I ⊕ K)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ K => XY.uniform)
  have he (b : I → Circle) (a : K → Circle) : e (b, a) = Sum.elim b a := by
    funext t
    cases t <;> rfl
  rw [← hp.integral_comp' F, integral_prod_symm (fun x => F (e x)) (hp.integrable_comp_of_integrable
    (hF.integrable_of_hasCompactSupport (.of_compactSpace _)))]
  simp only [he]

variable [DecidableEq I] [DecidableEq K]

theorem fixAngles_enlarge (S : Finset I) (v b : I → Circle) (a : K → Circle) :
    fixAngles (enlarge K S) (Sum.elim v 1) (Sum.elim b a) =
      Sum.elim (fixAngles S v b) a := by
  funext t
  cases t <;> simp [fixAngles]

theorem pinned_sum [Fintype I] [Fintype K] (S : Finset I) {F : (I ⊕ K → Circle) → ℝ}
    (hF : Continuous F) (v : I → Circle) :
    pinned (enlarge K S) F (Sum.elim v 1) =
      ∫ a : K → Circle, ∫ b : I → Circle, F (Sum.elim (fixAngles S v b) a)
        ∂XY.product I ∂XY.product K := by
  have hc : Continuous (fun z => F (fixAngles (enlarge K S) (Sum.elim v 1) z)) :=
    hF.comp ((continuous_fixAngles _).comp (continuous_const.prodMk continuous_id))
  rw [pinned, integral_sum _ hc]
  simp only [fixAngles_enlarge]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
