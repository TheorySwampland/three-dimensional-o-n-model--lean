module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Tilt

/-! Start the vacuum computation on the exact finite microscopic word. No extension of the hidden state appears in the starting activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] (T : Translation.Tilt A)

def single : Gas Site where
  clash := Eq
  self _ := rfl
  symm := Eq.symm

def initial (t : ℂ) (i : Site) (x : ↥T.zone → A) : ℂ :=
  if hi : i ∈ T.zone then T.u i (x ⟨i,hi⟩) t else 0

theorem single_eq {E : Type} [CommSemiring E] (V : Site → E) (S : Finset Site) :
    single.partition V S = ∏ i ∈ S, (1 + V i) := by
  have he : single.families S = S.powerset := by
    rw [Gas.families,filter_true_of_mem]
    exact fun _ _ _ _ _ _ h => h
  rw [Gas.partition,he,prod_one_add]

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

def average : ((↥T.zone → A) → ℂ) →ₗ[ℂ] ℂ where
  toFun F := ∑ x, (entries T.base T.zone x:ℂ) * F x
  map_add' F G := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c F := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem start (t : ℂ) :
    T.partition t = average T (single.partition (initial T t) T.zone) := by
  have hs : DependsOn (T.raw ∅) (↑T.zone : Set Site) := by
    simpa only [sdiff_empty] using T.raw_support ∅
  rw [Translation.Tilt.partition,scan_eq T.base hs,Finset.sum_apply,single_eq]
  refine sum_congr rfl fun x _ => ?_
  rw [Translation.Tilt.raw,sdiff_empty,Finset.prod_apply]
  refine congrArg ((entries T.base T.zone x:ℂ) * ·) (prod_congr rfl fun i hi => ?_)
  simp only [Pi.add_apply,Pi.one_apply,initial,Translation.complete,dite_eq_left hi]

theorem trial_nonzero (t : ℂ) (h : Reduction single T.zone (initial T t) (average T)) :
    T.partition t ≠ 0 := (start T t).symm ▸ h.nonzero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
