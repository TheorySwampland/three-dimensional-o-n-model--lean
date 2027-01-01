module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Color

/-! Recover every signed permutation of a compact color moment directly from the moving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical

open MeasureTheory Critical
open Recovery.Letter.Restart.Symmetry (Spin spin_component)
open Meet.Restart.Tagged.Omit (internal)
open Stress.Color (coeff)

variable {μ : FieldLaw 2} {n : ℕ}

theorem SignedLaw.moment (h : SignedLaw μ)
    (e : Equiv.Perm (Fin (2 : ℕ+))) (s : Fin (2 : ℕ+) → Bool)
    (l : Fin n → Fin (2 : ℕ+)) (f : Fin n → RealTest) :
    mixedMoment μ (fun i => componentTest (N := 2) (l i) (f i)) =
      (∏ i, coeff s (l i)) * mixedMoment μ (fun i => componentTest (N := 2) (e (l i)) (f i)) := by
  let a : Recovery.Letter.Restart.Symmetry.Spin := ⟨e,fun i => !s i⟩
  have he (i : Fin (2 : ℕ+)) (q : RealTest) :
      internal a (componentTest (N := 2) i q) = coeff s i • componentTest (N := 2) (e i) q := by
    have hs : a.sign i = coeff s i := by
      cases h : s i <;> simp [a,Recovery.Letter.Restart.Symmetry.Signed.sign,coeff,Stress.direction,h]
    apply SchwartzMap.ext
    intro x
    exact (spin_component a i q x).trans (by rw [hs]; rfl)
  have hm := h.preserving a
  have hc : Continuous (fun ω : Field 2 => ∏ i, ω (componentTest (N := 2) (l i) (f i))) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  unfold mixedMoment
  conv_lhs => rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [ContinuousLinearMap.comp_apply,he,map_smul,smul_eq_mul,
    Finset.prod_mul_distrib,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
end
