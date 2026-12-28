module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.Decay

/-! A single-site Bayes identity implies exact forward transport
of all word probabilities. Successive eliminations use the DLR
identity of the formally moving law and the true joint block
probabilities of the given channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse

open Reference Module MvPowerSeries
open scoped Classical

variable {A ι : Type} [Fintype A] [Fintype ι] {c : ℕ} {K : Channel c A}
    {E W : Type*} [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W]
    {F : ι → MvPowerSeries ι ℝ} {R : System F E W} {C : Events A ι W}

structure Bayes (K : Channel c A) (R : System F E W) (C : Events A ι W) : Prop where
  outside : ∀ {i : Site} {S : Finset Site}, i ∉ S → ∀ x w,
    R.condition i (C.mark S x w) = C.mark S x (R.condition i w)
  insert : ∀ (i : Site) x w, R.condition i (C.mark {i} x (R.backward w)) =
    R.condition i (R.backward (C.pull K {i} x w))

namespace Bayes

variable (h : Bayes K R C) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) (hm : R.Decays)

include h hz hd hm

theorem eliminate (S : Finset Site) (x : ↥S → A) (w : W) :
    R.value (C.mark S x (R.backward w)) = R.value (R.backward (C.pull K S x w)) := by
  induction S using Finset.induction_on generalizing w with
  | empty => rw [C.empty,C.pull_empty]
  | @insert i S hi ih =>
    rw [C.insert_mark,C.insert_pull K hi,← ih,← R.dlr hz hd hm i,h.outside hi,h.insert,
      ← h.outside hi,R.dlr hz hd hm]

theorem joint (S : Finset Site) (x : ↥S → A) (w : W) :
    R.value (C.pull K S x w) =
      subst (step F) (R.value (C.mark S x (R.backward w))) := by
  rw [h.eliminate hz hd hm,R.reverse (C.pull K S x w)]

theorem carries (u : W) (hu : R.backward u = u) :
    Carries K (C.law R u) F := by
  rintro ⟨S,x⟩
  have he := h.joint hz hd hm S x u
  rw [hu] at he
  refine Eq.trans ?_ he
  rw [C.pull_apply,map_sum,update_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Basis ι ℝ X} {D : Detector A X} {q : Letters A}

def experiment (u : W) (hu : R.backward u = u) (hq : K.push q = q)
    (he : ∀ x, constantCoeff (C.law R u x) = frequency q x)
    (t : ι → ℝ) (hx : ∀ i, column b D _ (C.law R u) i = MvPowerSeries.C (t i) + MvPowerSeries.X i) :
    Experiment K b D (C.law R u) q :=
  Projective.of_orbit (p := C.law R u) (C.projective R u) hq he (h.carries hz hd hm u hu) hz hd t hx

end Bayes
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse
end
