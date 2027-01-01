module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pick the common ratio only after fixing the
exponents in the single-hole and geometric prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Rate

open Final.Boundary

variable {B J₀ K m n R h G C A ε L J κ M : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {δ d δ₀ δ₁ γ C₀ T : ℝ}

structure Safety (L T J κ δ δ₀ δ₁ d : ℝ) : Prop where
  ward : d ≤ δ₀
  single : d ≤ δ₁
  optical : 100*(L*κ)*d ≤ 1
  source : 100*(T*κ)*d ≤ 1
  geometric : 100*(J*κ)*d ≤ 1
  base : 100*κ*d ≤ 1
  local_test : κ*d ≤ δ₁
  small : d ≤ 1/100
  ward_scale : d ≤ δ/10^12

theorem safety (hd : δ₀ ∈ Ioc (0:ℝ) (δ/10^12))
    (he : δ₁ ∈ Ioc (0:ℝ) 1) (L T J κ : ℝ) :
    ∃ d ∈ Ioc (0:ℝ) 1, Safety L T J κ δ δ₀ δ₁ d := by
  have h (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ d in 𝓝[>] (0:ℝ), a*d ≤ b :=
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).const_mul a).eventually_le_const
      (by simpa using hb)
  have near {b : ℝ} (hb : 0 < b) : ∀ᶠ d in 𝓝[>] (0:ℝ), d < b :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)
  have hh : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioc (0:ℝ) 1 ∧ Safety L T J κ δ δ₀ δ₁ d := by
    filter_upwards [self_mem_nhdsWithin, near (by norm_num : (0:ℝ)<1/100),
      near hd.1,near he.1,
      h (100*(L*κ)) one_pos,h (100*(T*κ)) one_pos,h (100*(J*κ)) one_pos,
      h (100*κ) one_pos,h κ he.1] with d h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    exact ⟨⟨h₀,(le_of_lt h₁).trans (by norm_num)⟩,le_of_lt h₂,le_of_lt h₃,h₄,h₅,h₆,
      h₇,h₈,le_of_lt h₁,(le_of_lt h₂).trans hd.2⟩
  exact hh.exists

namespace Safety

variable (a : Safety L T J κ δ δ₀ δ₁ d) (hr : s.Room r d C₀)

include a hr

theorem outer (hk : 1 ≤ κ) (he : δ₁ ∈ Ioc (0:ℝ) 1) :
    κ*r.b_x ∈ Ioc (0:ℝ) (δ₁*r.b_f) := by
  have hb := hr.sensor.2.trans (mul_le_of_le_one_left hr.field.1.le (a.single.trans he.2))
  refine ⟨mul_pos (zero_lt_one.trans_le hk) hr.annulus.1,?_⟩
  refine (mul_le_mul_of_nonneg_left hr.annulus.2 (zero_le_one.trans hk)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul a.local_test hb hr.sensor.1.le he.1.le

theorem distance (hγ : γ ≤ r.b_x) : 2*r.b₂ + 2*r.b_x + γ < 1 := by
  have hh : d ≤ 1 := a.small.trans (by norm_num)
  have h {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) (d*y)) (hy : 0 < y) : x ≤ y :=
    hx.2.trans (mul_le_of_le_one_left hy.le hh)
  linarith only [hγ,a.small,hr.exponent.2,h hr.outer hr.exponent.1,h hr.inner hr.outer.1,
    h hr.field hr.inner.1,h hr.sensor hr.field.1,h hr.annulus hr.sensor.1]

end Safety

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
