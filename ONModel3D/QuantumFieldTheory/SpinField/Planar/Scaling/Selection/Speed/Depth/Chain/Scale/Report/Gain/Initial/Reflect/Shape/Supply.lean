module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Stock
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A common starting radius and small-distance interval for all stages of a prescribed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}
    {x : Grid K n} {g y u c d : ℝ}

open Real (log exp)
open Trace (Poly close_to_zero log_large)
open Recovery.Layer.Band.Tree (extent width_extent)
open NonGaussian MeasureTheory Stress.Fixed

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Physics} {ε : ℝ} {s : Request P B y u ε} {r₀ : ℕ}

theorem size (hd : 0 < d) (hd' : d ≤ 1) :
    ((box (4*radius d)).card:ℝ) ≤ P.cost*d^(-(1/10:ℝ)) := by
  have he : 4*radius d ≤ Trace.outer d := by unfold Trace.outer radius; omega
  exact ((Nat.cast_le.mpr (Finset.card_le_card (Critical.Cut.box_subset he))).trans
    (Trace.outer_size hd hd')).trans
      (mul_le_mul_of_nonneg_right P.large (Real.rpow_nonneg hd.le _))

theorem extent_bound :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 1+((4*radius d:ℕ):ℝ) ≤ d⁻¹ := by
  obtain ⟨δ,hδ,hδ',h⟩ := absorb_power 5 (-1) (-(1/30)) (by norm_num)
  filter_upwards [close_to_zero hδ] with d hd
  have hu := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd.1 (hd.2.le.trans hδ')
    (by norm_num : -(1/30:ℝ) ≤ 0)
  have hf : (radius d:ℝ) ≤ d^(-(1/30:ℝ)) := Nat.floor_le (Real.rpow_nonneg hd.1.le _)
  have hh := h d hd.1 hd.2.le
  rw [show d^(-(1:ℝ)) = d⁻¹ by rw [Real.rpow_neg hd.1.le,Real.rpow_one]] at hh
  push_cast
  linarith only [hu,hf,hh]

theorem Request.rates (s : Request P B y u ε) (hd : 0 < d) (hd' : d ≤ 1)
    (he : 1+((4*radius d:ℕ):ℝ) ≤ d⁻¹) :
    Rates P.b P.gain (allowance B) (extra s.K B) s.c P.κ P.H P.W P.cost d (4*radius d) := by
  refine ⟨P.dim,P.upper,P.pos,?_,?_,le_max_left _ _,s.narrow.1,s.narrow.2,P.floor,P.unit,
    P.cuts.one,P.wall,hd,hd',he,?_,?_,?_⟩
  · unfold Physics.gain
    linarith
  · unfold allowance
    positivity
  · exact (by norm_num : (7:ℝ) ≤ 10000).trans P.large
  · exact (le_max_left _ _).trans (le_max_right _ _)
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem supply (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (s : Request P B y u ε) : ∃ r₀ : ℕ, ∀ᶠ d in 𝓝[>] (0:ℝ), Stock A s r₀ d := by
  have hA := allowance_large s.order
  obtain ⟨r₁,_,δ,hδ,hs⟩ :=
    Mirror.shell P.free P.pos (by linarith only [hA] : 0 < allowance B) s.narrow.1
  obtain ⟨r₂,γ,hγ,hc⟩ := Readout.control A P.free s.narrow.1 P.cost
  obtain ⟨μ,hμ,hb⟩ := Mirror.budget s.K P.dim P.pos (by linarith only [P.low])
    hA (by linarith only [P.nonneg] : 0 ≤ 2*P.cost) s.drop s.bound
  have hp := (Trace.Poly.const zero_le_two).absorb
    (by linarith only [P.pos] : 0 < 5*P.gain)
  refine ⟨max r₁ r₂,?_⟩
  filter_upwards [close_to_zero hδ,close_to_zero hγ,close_to_zero hμ,
    close_to_zero (by norm_num : (0:ℝ) < 1/4),hp,extent_bound] with d hd hh hu ht hr he
  have hd₁ : d ≤ 1 := ht.2.le.trans (by norm_num)
  refine ⟨s.rates hd.1 hd₁ he,?_,hc _ (le_max_right _ _) d hd.1 hh.2.le,hb d hd.1 hu.2.le,
    size hd.1 hd₁,ht.2.le,by linarith only [hr]⟩
  intro U hU r h L X hh₀
  exact hs hd.1 hd.2.le hU ((le_max_left _ _).trans hh₀)

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
