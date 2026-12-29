module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Band
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Location
import Mathlib.Tactic.Linarith

/-! The same annular report serves any pair of finite records at
the required positive physical separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {β X M ε : ℝ} {ν : ProbabilityMeasure Ω} {Y L R : Ramp.Panel}
    {r : ℕ} {d : Ramp.Rate}

open Finset

private theorem centered (U : Finset Site) : move 0 U = U := by
  ext x
  simpa using mem_move (Λ := U) 0 x

private theorem lower (r : ℕ) : Ramp.ball 0 r 1 = box r := by
  rw [Ramp.ball,centered,one_mul,Nat.floor_natCast]

private theorem upper (r : ℕ) : Ramp.ball 0 r 2 = box (2*r) := by
  rw [Ramp.ball,centered,show (2:ℝ) * r = ↑(2*r : ℕ) by push_cast; rfl,Nat.floor_natCast]

private theorem grow {a : ℕ → Spacing} (ha : Tendsto a atTop atBot) :
    Tendsto (fun i => Panel.radius (a i)) atTop atTop := by
  apply tendsto_atTop_mono _ (Planar.Recovery.Layer.grows.comp ha)
  intro i
  change ⌈(a i).val⁻¹⌉₊ ≤ 4 * ⌈(a i).val⁻¹⌉₊
  omega

variable {a : ℕ → Spacing} {A B : ℕ → Finset Site}
    {μ : ℕ → ProbabilityMeasure Ω}

theorem annulus (ha : Tendsto a atTop atBot)
    (hs : ∀ᶠ i in atTop, A i ⊆ box ⌊(a i).val⁻¹⌋₊ ∧
      Disjoint (B i) (box (16*⌊(a i).val⁻¹⌋₊)))
    (hd : ∀ᶠ i in atTop, Exchange (μ i) d (Panel.radius (a i)) ∧
      End (μ i) d (Panel.radius (a i))) :
    Panel.Noisy μ a A B := by
  apply Panel.noisy_of_both ha
  intro ε hε
  obtain ⟨M,hM,hm⟩ := fixed d hε
  refine ⟨M,hM,?_⟩
  filter_upwards [hs,hd,(grow ha).eventually hm,(grow ha).eventually (eventually_ge_atTop 8)]
    with i hi hx hf hh
  let r := Panel.radius (a i)
  have hc : ⌈(a i).val⁻¹⌉₊ ≤ ⌊(a i).val⁻¹⌋₊ + 1 := by
    exact Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)
  have hu : 2*r ≤ 16*⌊(a i).val⁻¹⌋₊ := by
    change 8 ≤ 4 * ⌈(a i).val⁻¹⌉₊ at hh
    change 2*(4 * ⌈(a i).val⁻¹⌉₊) ≤ _
    omega
  have hl : ⌊(a i).val⁻¹⌋₊ ≤ r := by
    have h := Nat.floor_le_ceil (a i).val⁻¹
    unfold r Panel.radius
    omega
  let g : Ramp.Gap 0 r ∅ :=
    ⟨1,2,le_rfl,by norm_num,le_rfl,A i,B i,
      by rw [lower]; exact hi.1.trans (Critical.Cut.box_subset hl),
      by rw [upper]; exact hi.2.mono_right (Critical.Cut.box_subset hu),
      disjoint_empty_right _,disjoint_empty_right _⟩
  obtain ⟨Y,hy,hb⟩ := hf (μ i) hx.1 hx.2 g (by norm_num [Ramp.Gap.width,g])
  have he : g.band = Panel.band (a i) := by
    change Ramp.ball 0 r 2 \ Ramp.ball 0 r 1 = _
    rw [lower,upper]
    rfl
  exact ⟨Y,he ▸ hy,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
