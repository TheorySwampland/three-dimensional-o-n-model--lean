module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Chosen
import Mathlib.Tactic.Linarith

/-! Realized experiments and exact pushes are tested on the same
signed interval. Every fixed multiple of the logarithmic window fits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry

open Filter MeasureTheory Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (Track layers)
open Chain.Scale.Report.Gain.Temporal (Realized)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Meet.Weight (actual)
open Real (exp)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε κ : ℝ}
    {l₀ l : Filter ℕ} {w J α : ℕ → ℝ} {y : ℕ → Letters A} {v : Letters A}
    {R S a : ℕ → ℕ}

def Covered (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (y : ℕ → Letters A) (ε : ℝ) (L s r : ℕ) : Prop :=
  ∀ j : ℤ, j.natAbs ≤ r →
    K.push (layers y s j) = layers y s (j+1) ∧
    ∀ t ≤ 2*r, Realized ν hc (layers y s j) ε L t

open Chain.Scale.Report.Gain.Interior (Available)

theorem covered_depth (hw : PositiveScale l₀ w)
    (hv : Available ν hc ε l₀ w (layers y)) (ht : Track l₀ w K v (layers y) κ)
    (L T : ℕ) :
    ∀ᶠ s in l₀, Covered ν hc y ε L s (depth w T s) := by
  let D := (T:ℝ)+1
  filter_upwards [hw.upper_depth T,eventually_comap.mp (ht.push D),hv L (2*D)]
    with s hd hp hs j hj
  have hd' : (depth w T s:ℝ) ≤ D * window w s := hd
  have hj' := (Nat.cast_le.mpr hj).trans hd'
  refine ⟨hp ⟨s,j,hj'⟩ rfl,fun t ht' => hs j ?_ t ?_⟩
  · linarith only [hj',(Nat.cast_nonneg (α := ℝ) j.natAbs)]
  have ht'' : (t:ℝ) ≤ 2*(depth w T s:ℝ) := by exact_mod_cast ht'
  linarith only [ht'',hd']

theorem depth_fits (ho : window w =o[l₀] fun s => (R s:ℝ)) (T : ℕ) :
    ∀ᶠ s in l₀, depth w T s ≤ R s := by
  filter_upwards [(ho.const_mul_left (T:ℝ)).bound one_pos] with s hs
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs
  exact Nat.ceil_le.mpr ((le_abs_self _).trans hs)

theorem depth_room (hw : PositiveScale l₀ w)
    (h : ∀ T : ℕ, ∀ᶠ s in l₀, depth w T s ≤ R s) :
    window w =o[l₀] fun s => (R s:ℝ) := by
  refine IsLittleO.of_bound fun c hc => ?_
  obtain ⟨T,hT⟩ := exists_nat_ge c⁻¹
  filter_upwards [hw.large,h T] with s hs ht
  rw [Real.norm_of_nonneg (zero_le_one.trans hs),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (inv_mul_le_iff₀ hc).mp
    ((mul_le_mul_of_nonneg_right hT (zero_le_one.trans hs)).trans
      ((Meet.lower_depth w _ _).trans (Nat.cast_le.mpr ht)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry
end
