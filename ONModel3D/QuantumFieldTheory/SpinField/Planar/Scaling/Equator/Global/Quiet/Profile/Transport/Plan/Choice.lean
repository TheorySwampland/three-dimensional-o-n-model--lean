module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose both exponents before the physical rates are specified. The
choices use only the transfer exponents of the state and the compact family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Insertion (expense Pricing)
variable {ν : State} {B : ℝ} {s : Scales} {c : Costs ν} {κ : Primitive.Control}
    {σ : ℝ} {D N : ℕ → ℝ}

open Insertion (Frame)
open Frame (Shell)
open Selection.Observation.Estimate.Discrete (Raw)
variable {Λ : Shell ν B κ} {Y : ℕ → Observable} {V : ℕ → Fin 3 → Observable}
    {U : ℕ → Raw} {J L A H C : ℝ}

open Rigid.Special.Final (Rates)
open Rigid.Special.Source (Room)
variable {δ δ₀ C₀ : ℝ} {a : Record ν B κ} {r₀ : Rates}

structure Choice (c : Costs ν) (κ : Primitive.Control) (p σ δ δ₀ : ℝ) : Prop where
  first : δ ∈ Ioc (0:ℝ) 1
  second : δ₀ ∈ Ioc (0:ℝ) (δ/10^12)
  slow : 8192*δ ≤ 1
  holder : 128*δ ≤ σ
  localize : (32*(c.rate.β+c.rate.E.α)+2048)*δ₀ ≤ c.rate.E.α
  source : 64*δ₀ ≤ κ.c
  room : (16+4*κ.δ)*δ₀ ≤ 128*κ.δ
  exterior : 16*δ₀ ≤ p-1
  mesh : 16384*δ₀ ≤ 1
  power : p ∈ Ioc (1:ℝ) (9/8)

theorem choice (c : Costs ν) (κ : Primitive.Control) (hp : p ∈ Ioc (1:ℝ) (9/8))
    (hs : 0 < σ) : ∃ δ δ₀, Choice c κ p σ δ δ₀ := by
  let δ := min (1/8192) (σ/128)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨h₁,h₂⟩ : δ ≤ 1/8192 ∧ δ ≤ σ/128 := ⟨min_le_left ..,min_le_right ..⟩
  let A := 32*(c.rate.β+c.rate.E.α)+2048
  have ha := c.rate.E.test.gain
  have hb : 0 < c.rate.β := by linarith only [c.rate.power.1]
  have hA : 0 < A := by unfold A; positivity
  have hc := κ.rate
  have hg := κ.gap.1
  have ht := sub_pos.mpr hp.1
  let e := min (δ/10^12) (min (c.rate.E.α/A)
    (min (κ.c/64) (min (128*κ.δ/(16+4*κ.δ)) ((p-1)/16))))
  have he : 0 < e := by unfold e; positivity
  have hh : e ≤ δ/10^12 ∧ e ≤ c.rate.E.α/A ∧ e ≤ κ.c/64 ∧
      e ≤ 128*κ.δ/(16+4*κ.δ) ∧ e ≤ (p-1)/16 := by
    simp only [← le_min_iff]
    exact le_rfl
  refine ⟨δ,e,⟨hd,by linarith only [h₁]⟩,⟨he,hh.1⟩,by linarith only [h₁],
    by linarith only [h₂],?_,by linarith only [hh.2.2.1],?_,by linarith only [hh.2.2.2.2],
    by linarith only [hh.1,h₁],hp⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hA).mp hh.2.1
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hh.2.2.2.1

abbrev Space (κ : Primitive.Control) (r : Rates) (δ₀ : ℝ) :=
  Rigid.Special.Source.Room κ δ₀ 8 r.b r.b₄ r.b₂ r.b_f r.b_h r.b_x r.C

def plan (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (hc : Choice c κ p σ δ δ₀)
    (h : Space κ r₀ δ₀) : Scales where
  deep := M
  b := r₀.b
  w := r₀.b₄
  q := r₀.b₂
  e := 8*δ*r₀.b₂
  large := hM
  positive := mul_pos (mul_pos (by norm_num) hc.first.1) h.inner.1
  target := by linarith only [mul_le_mul_of_nonneg_right hc.slow h.inner.1.le]
  annular := by
    have hd : 16*δ₀ ≤ 1 := by linarith only [hc.mesh,hc.second.1]
    linarith only [h.inner.2,mul_le_mul_of_nonneg_right hd h.outer.1.le]
  mesh := by linarith only [h.outer.2,mul_le_mul_of_nonneg_right hc.mesh h.exponent.1.le]

theorem reserve (hM : Tendsto M atTop atTop) (hc : Choice c κ p σ δ δ₀)
    (h : Space κ r₀ δ₀) : Reserve (plan M hM hc h) c κ p σ := by
  have ha := c.rate.E.test.gain
  have hb : 0 < c.rate.β := by linarith only [c.rate.power.1]
  have hg := κ.gap.1
  constructor
  · exact (mul_le_mul_of_nonneg_left h.outer.2 (by positivity)).trans
      ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right hc.localize h.exponent.1.le))
  · exact (mul_le_mul_of_nonneg_left h.exponent.2 (by norm_num : (0:ℝ) ≤ 64)).trans hc.source
  · exact (mul_le_mul_of_nonneg_left h.inner.2 (by positivity)).trans
      ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right hc.room h.outer.1.le))
  · exact (mul_le_mul_of_nonneg_left h.inner.2 (by norm_num : (0:ℝ) ≤ 16)).trans
      ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right hc.exterior h.outer.1.le))
  · exact hc.power
  change 16*(8*δ*r₀.b₂) ≤ σ*r₀.b₂
  linarith only [mul_le_mul_of_nonneg_right hc.holder h.inner.1.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
