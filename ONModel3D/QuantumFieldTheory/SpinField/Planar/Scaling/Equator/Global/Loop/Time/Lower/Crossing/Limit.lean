module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Shift
import Mathlib.Tactic.Linarith

/-! Equality of the limiting ordered matrix elements on the real time axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Real
open Complex (I)
open scoped Topology

variable {ι : Type*} {V : Filter ι} {s u : ℝ}
    {g h : ι → ℂ → ℂ} {P Q : ℂ → ℂ}

/-- One interpolant matches the two ordered expressions away from the shared time axis. -/
def Passage (V : Filter ι) (s u : ℝ) (g h : ι → ℂ → ℂ) : Prop :=
  ∃ (A : ι → ℝ) (B d H : ℝ), Tendsto A V atTop ∧ 0 < d ∧ d ≤ s ∧ |u|+3*d ≤ H ∧
    ∀ᶠ i in V, ∃ f : ℂ → ℂ,
      Match (A i) B d H f (g i) ∧ Match (A i) B d H (fun z => f (-z)) (h i)

theorem Passage.boundary [V.NeBot] (m : Passage V s u g h)
    (hp : ∀ z : ℂ, 0 < z.re → z.re < s → Tendsto (fun i => g i z) V (𝓝 (P z)))
    (hq : ∀ z : ℂ, 0 < z.re → z.re < s → Tendsto (fun i => h i z) V (𝓝 (Q (-z))))
    (hc : ContinuousOn P {z : ℂ | 0 ≤ z.re ∧ z.re ≤ s})
    (hd : ContinuousOn Q {z : ℂ | -s ≤ z.re ∧ z.re ≤ 0}) :
    P (u*I) = Q (u*I) := by
  obtain ⟨A,B,d,H,hA,hpos,hs,hu,hmatch⟩ := m
  have hs₀ := hpos.le.trans hs
  let p (a : ℝ) := (a:ℂ) + (u:ℂ)*I
  let q (a : ℝ) := (a:ℂ) + -((u:ℂ)*I)
  have hp₀ : Tendsto (fun a => P (p a)) (𝓝[>] (0:ℝ)) (𝓝 (P (u*I))) := by
    refine ((hc ((u:ℂ)*I) (by simp [hs₀])).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩ : Tendsto p _ _)
    · simpa [p] using (show Continuous p by unfold p; fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    filter_upwards [Ioo_mem_nhdsGT hpos] with a ha
    simpa [p] using And.intro ha.1.le (ha.2.le.trans hs)
  have hq₀ : Tendsto (fun a => Q (-q a)) (𝓝[>] (0:ℝ)) (𝓝 (Q (u*I))) := by
    refine ((hd ((u:ℂ)*I) (by simp [hs₀])).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩ : Tendsto (fun a => -q a) _ _)
    · simpa [q] using (show Continuous (fun a => -q a) by unfold q; fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    filter_upwards [Ioo_mem_nhdsGT hpos] with a ha
    simpa [q] using And.intro (ha.2.le.trans hs) ha.1.le
  have hzero : Tendsto (fun a : ℝ => (4*(11*B)/d)*a) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.const_mul (4*(11*B)/d)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto (hp₀.sub hq₀).norm hzero ?_
  filter_upwards [Ioo_mem_nhdsGT hpos] with a ha
  have hpa : 0 < (p a).re := by simpa [p] using ha.1
  have hqa : 0 < (q a).re := by simpa [q] using ha.1
  have hl := hp _ hpa (by simpa [p] using ha.2.trans_le hs)
  have hr := hq _ hqa (by simpa [q] using ha.2.trans_le hs)
  have he : Tendsto (fun i => exp (-(A i*(d*a)))) V (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hA.atTop_mul_const (mul_pos hpos ha.1)))
  have ht := ((he.const_mul (10*B)).const_mul 2).const_add ((4*(11*B)/d)*a)
  rw [mul_zero,mul_zero,add_zero] at ht
  refine le_of_tendsto_of_tendsto (hl.sub hr).norm ht ?_
  filter_upwards [hmatch] with i hi
  obtain ⟨_,m,n⟩ := hi
  exact m.bridge n hu ha.1.le ha.2

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
