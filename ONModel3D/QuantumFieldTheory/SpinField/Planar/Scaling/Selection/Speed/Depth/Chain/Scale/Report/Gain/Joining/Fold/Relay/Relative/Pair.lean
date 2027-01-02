module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Telescope the real exterior word without ever replacing the input wall price by a supremum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Finset MeasureTheory TreeJet TreeJet.Replace
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Thermal.Dose.Prediction (Clear)
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Meet.Marker (word mix rest)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {μ : ProbabilityMeasure Ω} {H : Observable} {m : ℕ} {C D η : ℝ}
    {I : Type} [Fintype I] {z : I → Site} {l : I → ℕ} {f g : I → Observable}

omit [Fintype I] in
theorem comparison_of_frame (h : Frame μ z l f g D η) : Comparison l f g D η := by
  have bound (F : Observable) (r : ℕ) (hF : IsBoundedObservable F)
      (hc : ∀ σ, |WallGate.Door.predict r F σ| ≤ D) : prediction F r ≤ D := by
    rw [prediction_wall hF.1]
    refine (integral_mono ((hF.gibbsAverage _).integrable _).abs
      (integrable_const _) hc).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  refine ⟨h.original,h.surrogate,fun i =>
    bound _ _ (h.leg i).original (h.leg i).cap,fun i =>
    bound _ _ (h.leg i).bound (h.leg i).projected,fun i => ?_⟩
  rw [show f i-g i = (-1:ℝ) • (g i-f i) by rw [neg_one_smul,neg_sub],
    prediction_smul,abs_neg,abs_one,one_mul,prediction_wall
      (((h.leg i).bound.sub (h.leg i).original).1)]
  exact (h.leg i).cube

theorem changed_word (f g : I → Observable) (z : I → Site) (a : Finset I) (i : I) (σ : Ω) :
    word univ (localize z (change f g a i)) σ =
      (localize z f i σ-localize z g i σ) * rest univ a i (localize z f) (localize z g) σ := by
  rw [Meet.Marker.word,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp only [localize,change,ite_true,relocate,Function.comp_apply,Pi.sub_apply]
  refine prod_congr rfl fun j hj => ?_
  simp only [localize,change,ite_eq_right (ne_of_mem_erase hj),mix]
  split <;> rfl

theorem comparison_price (h : Comparison l f g D η)
    (hμ : IsFreeBoundaryState betaChi μ) (hC : 0 < C) (hc : CutPrice C)
    (hz : ClearAt z l m) (hh : IsBoundedObservable H) (hs : DependsOn H (box m : Set Site)) :
    |(∫ σ, word univ (localize z f) σ * H σ ∂μ.toMeasure) -
      (∫ σ, word univ (localize z g) σ * H σ ∂μ.toMeasure)| ≤
        (Fintype.card I * (C*(C*η * (max 1 (C*D))^(Fintype.card I)))) * prediction H m := by
  rw [mul_assoc (Fintype.card I:ℝ),← card_univ]
  apply telescope
  intro a _ i _ _
  rw [card_univ]
  have ha := (h.left.local_bounded z i).mul
    ((rest_bounded (s := univ) (a := a) (i := i) (h.left.local_bounded z) (h.right.local_bounded z)).mul hh)
  have hb := (h.right.local_bounded z i).mul
    ((rest_bounded (s := univ) (a := a) (i := i) (h.left.local_bounded z) (h.right.local_bounded z)).mul hh)
  rw [← integral_sub (ha.integrable μ) (hb.integrable μ)]
  have he := product hμ hC hc hz (h.factors a i) hh hs
  refine le_trans (le_of_eq ?_) (he.trans ((mul_le_mul_of_nonneg_left (h.fee a i hC)
    (mul_nonneg hC.le (prediction_nonneg ..))).trans_eq (by ring)))
  apply congrArg abs
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [changed_word,← sub_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
