module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Heat

/-! # Vanishing of the residual normal translation

Differentiate the compensated two-point function first on `(x,x)`,
then on `(L x,x)`. The second derivative is the positive square of
the residual translation. The finite primary space and the ambient
space of all descendants may have different carriers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Grading.Action V} {H : ℝ → Grading.Form V} {L : Module.End ℝ V}
    {x y : V} {d : ℝ}

theorem residual_pair_zero (h : A.Heat H L) (hx : A.Primary d x) (hy : A.Primary d y)
    {b : ℝ} (hc : ∀ r : ℝ, 0 < r → r^(2*d) * H r x y = b)
    {r : ℝ} (hr : 0 < r) : H r (L x) y = 0 := by
  have he : (fun t => t^(2*d) * H t x y) =ᶠ[𝓝 r] fun _ => b :=
    (lt_mem_nhds hr).mono fun t ht => hc t ht
  have hz := (h.derivative_weight hr hx hy).unique
    ((hasDerivAt_const r b).congr_of_eventuallyEq he)
  exact (mul_eq_zero.mp hz).resolve_left (Real.rpow_pos_of_pos hr _).ne'

theorem residual_zero (h : A.Heat H L) (hx : A.Primary d x)
    {b : ℝ} (hc : ∀ r : ℝ, 0 < r → r^(2*d) * H r x x = b) : L x = 0 := by
  have hv (r : ℝ) (hr : 0 < r) : r^(2*d) * H r (L x) x = 0 := by
    rw [residual_pair_zero h hx hx hc hr, mul_zero]
  have hz := residual_pair_zero h (h.primary hx) hx hv one_pos
  rw [h.residual 1 one_pos] at hz
  by_contra hn
  exact ((h.positive 1 one_pos).pos _ hn).ne' hz

variable {W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ} {q : ℝ}

theorem Primary.translation_zero (p : Primary m q W) (hm : (-1:ℝ)^m = 1) (hq : q < 1/2)
    (i : Fin 3) (hd : ∀ B, Regular q (p.entry (basis i) B))
    (B : W) (h : A.Heat H L) (hx : A.Primary d x)
    (he : ∀ r : ℝ, 0 < r → p.entry (basis i) B (r • basis i) = r^(2*d) * H r x x) :
    L x = 0 :=
  residual_zero h hx (b := p.entry (basis i) B (1 • basis i)) fun r hr =>
    (he r hr).symm.trans (p.axis_constant hm hq (.coord i) hd B hr one_pos)

theorem Primary.spin_two_translation (p : Primary 4 0 W)
    (i : Fin 3) (hd : ∀ B, Regular 0 (p.entry (basis i) B))
    (B : W) (h : A.Heat H L) (hx : A.Primary 3 x)
    (he : ∀ r : ℝ, 0 < r →
      p.F (r • basis i) B (p.C (basis i) B) = r^(6:ℕ) * H r x x) : L x = 0 := by
  refine p.translation_zero (by norm_num) (by norm_num) i hd B h hx fun r hr => ?_
  rw [entry, he r hr, show (2:ℝ) * 3 = ↑(6:ℕ) by norm_num, Real.rpow_natCast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
