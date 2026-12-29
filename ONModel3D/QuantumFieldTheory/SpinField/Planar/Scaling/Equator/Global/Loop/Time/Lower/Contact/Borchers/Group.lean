module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Tensor

/-! The real-time flow and its conjugation act separately on each tensor leg. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers

open Splitting UniqueCFT.Geometry.Wedge
open UniqueCFT.Diamond.Domain (TubeAxis)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def tensorMotion (e : Motion H) : Motion (Product H) := by
  let a : H →L[ℂ] H := e
  have ha : a ∈ unitary (H →L[ℂ] H) := (Unitary.linearIsometryEquiv.symm e).property
  obtain ⟨hl,hr⟩ := Unitary.mem_iff.mp ha
  refine Unitary.linearIsometryEquiv ⟨rep a a,Unitary.mem_iff.mpr ⟨?_,?_⟩⟩
  · rw [rep_star,rep_mul,hl,rep_one]
  · rw [rep_star,rep_mul,hr,rep_one]

def productFlow (V : Flow (Motion H)) : Flow (Motion (Product H)) where
  atTime t := tensorMotion (V t)
  add s t := by
    apply LinearIsometryEquiv.ext
    intro x
    change rep (↑(V (s+t)) : H →L[ℂ] H) (↑(V (s+t)) : H →L[ℂ] H) x =
      (rep (↑(V s) : H →L[ℂ] H) (↑(V s) : H →L[ℂ] H) *
        rep (↑(V t) : H →L[ℂ] H) (↑(V t) : H →L[ℂ] H)) x
    rw [V.add,rep_mul]
    rfl

theorem productFlow_real {D : TubeAxis H} {V : Flow (Motion H)}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x) (t : ℝ) (x : Product H) :
    (tensorAxis D D).act t x = productFlow V t x := by
  change rep (D.act t) (D.act t) x =
    rep (↑(V t) : H →L[ℂ] H) (↑(V t) : H →L[ℂ] H) x
  rw [show D.act (t : ℂ) = (↑(V t) : H →L[ℂ] H) from ContinuousLinearMap.ext (ha t)]

theorem productFlow_pair (V : Flow (Motion H)) (t : ℝ) (x y : H) :
    productFlow V t (pair x y) = pair (V t x) (V t y) :=
  rep_pair (↑(V t) : H →L[ℂ] H) (↑(V t) : H →L[ℂ] H) x y

theorem translate_rep (V : Flow (Motion H)) (t : ℝ) (A B : H →L[ℂ] H) :
    translate (productFlow V) t (rep A B) = rep (translate V t A) (translate V t B) := by
  apply ext_rep
  intro x y
  have hinv : (productFlow V t).symm (pair x y) = pair ((V t).symm x) ((V t).symm y) := by
    change (productFlow V t)⁻¹ (pair x y) = pair ((V t)⁻¹ x) ((V t)⁻¹ y)
    simpa only [Flow.neg] using productFlow_pair V (-t) x y
  rw [translate,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hinv,
    rep_pair,productFlow_pair,rep_pair]
  simp only [translate,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers
end
