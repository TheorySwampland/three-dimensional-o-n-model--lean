module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Stripe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! One annular signal in the actual units of the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Screen (ByPanel)
open StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure Ω} {d : Ramp.Rate} {r : ℕ}

def Checks (ν : ProbabilityMeasure Ω) (d : Ramp.Rate) (r : ℕ) : Prop :=
  ∀ n : ℕ,
    let N := Ramp.ratio r n
    d.H ≤ N → N ^ (4*d.p) ≤ r →
      Stripe ν (boxSum ν r) r (N^d.p) (N^(96*d.p)) ((N^d.α)⁻¹)

private theorem widen {X δ ε : ℝ} {Y L R : Ramp.Panel}
    (h : ByPanel ν X Y L R δ) (hh : δ ≤ ε) : ByPanel ν X Y L R ε := by
  intro F hf
  obtain ⟨q,hq,hu⟩ := h F hf
  exact ⟨q,hq,fun Z hz => (hu Z hz).trans hh⟩

theorem exchange (h : Checks ν d r) (hp : 1 ≤ d.α*d.p) :
    Screen.Exchange ν d r := by
  intro g n hm hw L R hl hr
  let N := Ramp.ratio r n
  have hn : 1 ≤ N := one_le_two.trans hm.two
  have ht : 0 < N ^ d.α := by linarith only [show 4 ≤ N ^ d.α from hm.power]
  have hs : N^d.p ∈ Set.Icc (0:ℝ) (N^(96*d.p)) :=
    ⟨zero_le_one.trans (one_le_pow₀ hn),pow_le_pow_right₀ hn (by omega)⟩
  obtain ⟨k,hk,hg,hk'⟩ := Belt.count (g := g) hm hp
  obtain ⟨ha,hb⟩ := (h n hm.large hw).both g hl hr hs (inv_pos.mpr ht) hk hg hk'
  have he : 2*(4*(N^d.α)⁻¹) ≤ d.limit N / 8 := by
    unfold Ramp.Rate.limit
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<8), le_div_iff₀ ht]
    have hc : 1 ≤ d.C^2 := one_le_pow₀ d.constant
    rw [show 2*(4*(N^d.α)⁻¹)*8*N^d.α = 64 by field_simp; norm_num]
    linarith only [hc]
  exact ⟨Belt.table (N^d.p) g.middle,
    ⟨Finset.Subset.refl _, fun _ _ => ⟨hs.1,le_rfl⟩⟩,widen ha he,widen hb he⟩

variable {b : ℕ → Length.Band} {a : ℕ → Spacing}

theorem step (hp : 1 ≤ d.α*d.p) (hc : 1000 * (1 + |betaChi|) ≤ d.C)
    (ht : ∀ᶠ i in atTop, Checks (XY.freeState (b i)) d (radius (a i))) :
    Step (fun i => XY.freeState (b i)) a := by
  refine ⟨d,?_⟩
  filter_upwards [ht] with i hi
  exact ⟨exchange hi hp, fun g _ h h' =>
    Screen.terminal (b i).property
      (XY.freeState_free (Length.in_band (b i).property).1.le) g h hc h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
