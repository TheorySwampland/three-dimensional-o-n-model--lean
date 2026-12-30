module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Control
import Mathlib.Tactic.Linarith

/-! The common side estimates for a remote coarse fault and a separated selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (cellValue)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {f g a : (Site → A) → ℝ}
    {r s l t u M R m : ℕ} {x z : Site} {U : ℝ} {v : Parameters}
    {p q : Letters A} {w w' : Price A} {T : Site → Word A M → Law A}

variable {P Q : Letters A} {G : Word A m → ℝ} {θ ρ : ℝ}

theorem Side.fault (h : Side v β p w) (hf : Earlier v l s f g)
    (hc : Control A v.ν v.c v.C v.start v.d) (hpaid : w s g ≤ U) (hU : v.d^v.a ≤ U)
    (ha : Rare p P Q G θ v.d) (ht : 2*(m+1) ≤ t) (hv : (m:ℝ)+1 ≤ v.d^v.c*t)
    (hx : 4*((s:ℝ)+t) < dist 0 z) (hy : 4*((s:ℝ)+t) < dist (pole l) z) :
    expect p (paired l f * (failure P Q G θ (Real.sqrt v.d) ∘ Reference.shift z)) ≤
      v.C*v.d^(1/6:ℝ)*U^2 := by
  cases h with
  | actual hp _ hℓ _ =>
    have hb := hc.single hp hℓ ha ht hv z
    exact ((hf.endpoints hp.repeated hpaid).triple v.cuts hp hb hx hy).trans v.rates.actual_fault
  | fixed hh _ hsep =>
    obtain ⟨u,hu,hg⟩ := hf.previous
    have hg₀ : Reads (moveBox 0 (box u)) g := by rwa [Wall.zero_box]
    have h₁ := hg.shift (pole l)
    have hb : Reads (box m) (failure P Q G θ (Real.sqrt v.d)) := failure_reads
    obtain ⟨_,_,hread⟩ := hf.current
    refine (hsep.triple hf.read hg₀ h₁ (hb.shift z) ?_ hu.inner (by omega : m ≤ t) hu.ratio
      hf.distance hx hy hpaid ((hg.expect_shift hh _).trans_le hpaid)
      (ha.failure_mean z)).trans (v.rates.stationary_fault hU)
    exact fun y => mul_le_mul (hf.dominate y) (hf.dominate _) (hread.pos _) (hg.pos _)

theorem Side.selection {K : ℕ} (h : Side v β p w) (hc : Control A v.ν v.c v.C v.start v.d)
    (ha : Rare p P Q G θ v.d) (hK : (K:ℝ)+1 ≤ v.J) (hr : v.n + m ≤ R)
    (hV : ((box v.n).card:ℝ) ≤ v.C*v.d^(-(1/10:ℝ)))
    (ht : 2*(m+1) ≤ t) (hv : (m:ℝ)+1 ≤ v.d^v.c*t) (hs : 8*(t:ℝ) < ρ) :
    chance p (box R) (crowd P Q G θ (Real.sqrt v.d) v.n K ρ) ≤ v.d^((K:ℝ)/20) := by
  cases h with
  | actual hp _ hℓ _ => exact hc.physical hp hℓ ha hr hV ht hv hs
  | fixed _ _ hp => exact hc.stationary hp hK ha hr hV ht hv hs

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
