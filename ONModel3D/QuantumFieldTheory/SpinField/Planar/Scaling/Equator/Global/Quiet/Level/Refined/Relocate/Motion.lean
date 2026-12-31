module

public import UniqueCFT.Entropy.Contact.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.External

/-! Pull the two square moment bounds and the even error back
along a physical motion fixing the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Relocate

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra
open Quarter (Control Square)
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω x y x' y' : H} {C ε : ℝ}

theorem bounded (u : Motion H) (a : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) (ha : ‖a‖ ≤ r) :
    ‖u.conjStarAlgEquiv a‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun z => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.norm_map]
  exact (a.le_of_opNorm_le ha _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem push (u : Motion H) (a : H →L[ℂ] H) (w : H) :
    expect w a = expect (u w) (u.conjStarAlgEquiv a) := by
  rw [expect_apply,expect_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.inner_map_map]

theorem square (u : Motion H) (hΩ : u Ω = Ω) (hM : conjugate u M = N)
    (hx : u x = x') (h : Square N Ω x' C) : Square M Ω x C := by
  intro a ha hp hn
  have hb := conjugate_mem u ha
  rw [hM] at hb
  have hk : 0 ≤ u.conjStarAlgEquiv a := by
    have he : star (CFC.sqrt a) * CFC.sqrt a = a := by
      rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self a hp]
    rw [← he,map_mul,map_star]
    exact star_mul_self_nonneg _
  rw [push u a x,push u a Ω,hx,hΩ]
  exact h _ hb hk (bounded u a zero_le_two hn)

theorem control (u : Motion H) (hΩ : u Ω = Ω) (hM : conjugate u M = N)
    (hx : u x = x') (hy : u y = y') (h : Control N Ω x' y' C ε) : Control M Ω x y C ε := by
  refine ⟨square u hΩ hM hx h.plus,square u hΩ hM hy h.minus,?_⟩
  intro a ha hn
  have hb := conjugate_mem u ha
  rw [hM] at hb
  rw [push u a x,push u a y,push u a Ω,hx,hy,hΩ]
  exact h.both _ hb (bounded u a zero_le_one hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Relocate
