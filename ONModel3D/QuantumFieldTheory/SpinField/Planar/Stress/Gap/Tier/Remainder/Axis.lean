module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder

/-! # Vanishing of the residual translation along every tested mirror

A derivative on each slot of the constant compensated ray gives a zero
mirror square. The translated insertion can exceed the cubic degree,
so definiteness is taken on the whole isotype. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Residual

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E} {H : ℝ → Form E}
    {a : Space} {x y : E} (R : Residual A U J H 4 3)

theorem constant_ray (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hx : x ∈ sector A U 4 3) (ha : Normal a) {r : ℝ} (hr : 0 < r) :
    R.K a (r • a) x x = R.K a a x x := by
  let p := R.primary hH
  have hd (Y : sector A U 4 3) : Regular (3-3) (p.entry a Y) := by
    change Regular (3-3) (fun z => R.F z (Y:E) (R.C a Y))
    rw [sub_self]
    exact R.regular rfl rfl _ Y.property _ (R.C_sector a Y.property)
  have he := p.axis_constant (by norm_num) (by norm_num) ha hd ⟨x,hx⟩ hr one_pos
  rw [one_smul] at he
  exact he

private theorem derivative_ray (ha : Normal a) (hx : x ∈ isotype A 4 3)
    (hy : y ∈ isotype A 4 3) {r b : ℝ} (hr : 0 < r)
    (he : ∀ s : ℝ, 0 < s → R.K a (s • a) x y = b) :
    fderiv ℝ (fun z => R.K a z x y) (r • a) a = 0 := by
  have hz := smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (ha.unit.trans_ne one_ne_zero))
  have hv : HasDerivAt (fun t : ℝ => t • a) a r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const a
  have hd := (R.K_analytic ha hx hy hz).differentiableAt.hasFDerivAt.comp_hasDerivAt r hv
  have hc : (fun t : ℝ => R.K a (t • a) x y) =ᶠ[𝓝 r] fun _ => b :=
    (lt_mem_nhds hr).mono fun t ht => he t ht
  exact hd.unique ((hasDerivAt_const r b).congr_of_eventuallyEq hc)

theorem derivative_square (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hx : x ∈ sector A U 4 3) (ha : Normal a) :
    R.G a (R.L a x) (J a (R.L a x)) = 0 := by
  have hne := norm_ne_zero_iff.mp (ha.unit.trans_ne one_ne_zero)
  have he (s : ℝ) (hs : 0 < s) : R.K a (s • a) (R.L a x) x = 0 := by
    rw [← R.K_first ha hx.2 hx.2 (smul_ne_zero hs.ne' hne)]
    exact R.derivative_ray ha hx.2 hx.2 hs fun _ ht => R.constant_ray hH hx ha ht
  have hl := R.stable a _ hx.2
  have hd := R.derivative_ray ha hl hx.2 one_pos he
  have ht : turn a a = a := by
    rw [turn_formula ha.unit,real_inner_self_eq_norm_sq,ha.unit,one_pow,one_smul]
    abel
  have hh := R.K_second ha hl hx.2 hne a
  rw [ht] at hh
  rw [one_smul,hh] at hd
  have hk := R.K_axis ha one_pos (R.L a x) hl
  rw [one_smul,Real.one_rpow,one_mul] at hk
  exact hk.symm.trans hd

theorem translation_axis (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hx : x ∈ sector A U 4 3) (ha : Normal a)
    (hstrict : ∀ y ∈ isotype A 4 3, R.G a y (J a y) = 0 → y = 0) :
    R.L a x = 0 :=
  hstrict _ (R.stable a _ hx.2) (R.derivative_square hH hx ha)

end Residual

namespace Ward

open Critical NonGaussian QFTInfra.Foundation
open Critical.Interaction hiding radius

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    {P : Tower.System ν ω n E}

theorem all_directions (R : Tower.Readings P) (S : Tower.Symmetry P)
    {A : Action P.carrier} {D : Fin 3 → Module.End ℝ P.carrier}
    (T : Residual A (P.quotient.space 3) S.J P.quotient.plane 4 3)
    (hG : T.G = R.G) (hL : T.L = remainder A D) {x : P.carrier}
    (hx : x ∈ sector A (P.quotient.space 3) 4 3) (u : Space) :
    physical D u x = shift A u x := by
  have hp := P.quotient_positive R.twist R.growing
  have hi (i : Fin 3) : remainder A D (basis i) x = 0 := by
    rw [← hL]
    refine T.translation_axis hp hx (.coord i) ?_
    intro y _ hy
    rw [hG] at hy
    have he := R.plane S i one_pos y y
    rw [one_smul,hy] at he
    exact (S.orient i).map_eq_zero_iff.mp ((hp 1 one_pos).zero he.symm)
  apply sub_eq_zero.mp
  change remainder A D u x = 0
  rw [remainder_sum]
  simp only [hi,smul_zero,Finset.sum_const_zero]

end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
