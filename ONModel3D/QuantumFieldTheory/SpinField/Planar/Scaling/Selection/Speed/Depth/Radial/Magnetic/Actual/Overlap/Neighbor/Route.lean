module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Size
import Mathlib.Tactic.Linarith

/-! Splice into the physical system on a common panel wide enough for either time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor

open Filter Reference MeasureTheory Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Residual (slice slot after)
open scoped Classical

local notation "Time" => ℕ × ℤ
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {m N L : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure Ω} {ε κ δ η : ℝ} {l g : Filter ℕ}
    {y w : ℕ → ℝ} {R S a j : ℕ → ℕ} {Z : ℕ → Letters A}

theorem wide (h : Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R (j s):ℝ)) : Wide l y (S ∘ j) := by
  have hS : ∀ᶠ s in l, Real.exp (2*R (j s)) ≤ 1+(S (j s):ℝ) :=
    hj.eventually (h.large.mono fun _ hh => hh.2.2)
  intro τ hτ
  obtain ⟨k,hk⟩ := exists_nat_gt τ
  filter_upwards [Residual.panel hy hr hS k,hy.pos,hy.zero.eventually_le_const one_pos,
    hj.eventually (h.hs.eventually (eventually_ge_atTop 1))] with s hs hp hu hm
  have hm' := Nat.cast_le (α := ℝ) |>.mpr hm
  rw [Real.rpow_neg hp.le]
  rw [← one_div]
  refine (one_div_le_one_div_of_le (pow_pos hp k)
    (show y s^k ≤ y s^τ by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hp hu hk.le) |>.trans ?_)
  rw [div_le_iff₀ (by positivity)] at hs
  have : 1 ≤ (S (j s):ℝ) := by simpa using hm'
  rw [div_le_iff₀ (pow_pos hp k)]
  simp only [Function.comp_apply]
  linarith only [hs,mul_le_mul_of_nonneg_left this (pow_pos hp k).le]

theorem common (h : Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hj : Tendsto j l g) (hj' : Tendsto (next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R (j s):ℝ))
    (hr' : window y =o[l] fun s => (R (next j s):ℝ)) : Wide l y (panel S j) := by
  intro τ hτ
  filter_upwards [wide h hj hy hr τ hτ,wide h hj' hy hr' τ hτ] with s h₁ h₂
  rw [panel,Nat.cast_min]
  exact le_min h₁ h₂

theorem route (h : Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hz : ∀ i, Lower (Z i) κ) (hh : ∀ i, Homogeneous (Z i))
    (hj : Tendsto j l g) (hj' : Tendsto (next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R (j s):ℝ))
    (hr' : window y =o[l] fun s => (R (next j s):ℝ)) :
    Inset.RouteTo ν hc κ ε L g Z l y (index Z (next j)) (panel S j) := by
  refine ⟨hz,hh,fun T => ?_⟩
  have ht := Geometry.inner_depth (R := R ∘ next j) hy hr' T
  have hu : ∀ᶠ s in l, depth y T s ≤ R (next j s) :=
    ht.mono fun _ h => by simp only [Function.comp_apply] at h; omega
  refine ⟨Geometry.inset a R (next j) (depth y T),h.inset_spans hj' hu,h.inset_windows hj' hu,?_⟩
  filter_upwards [hu,Geometry.inner_depth (R := R ∘ j) hy hr T,hj.eventually h.large,
    hj'.eventually h.large,hj'.eventually h.positions] with s hs h₀ h₁ h₂ hp
  simp only [Function.comp_apply] at h₀
  constructor
  · rw [panel,Nat.cast_min,← min_add_add_left]
    apply le_min
    · exact (Real.exp_le_exp.mpr (by exact_mod_cast (show depth y T s ≤ 2*R (j s) by omega))).trans h₁.2.2
    · exact (Real.exp_le_exp.mpr (by exact_mod_cast (show depth y T s ≤ 2*R (next j s) by omega))).trans h₂.2.2
  intro i _
  change Z (((next j s:ℤ)+((i:ℤ)-depth y T s)).toNat) =
    Z (a (next j s)+(R (next j s)-depth y T s)+(i+1))
  apply congrArg Z
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end
