module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Control
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A rescaled thermal field has an active path on a common dyadic
tail. Its magnetic moments, price and spatial bounds use the same
row-dependent multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision.Ring (spinUnit link factor reach)
open Harmonic.Spatial (index point unit unit_pos)
open Length.Return (Path Active Control)
open Reheat (Realization)
open Bond (price)
open scoped Topology

open Reheat (componentKernel)
open Collision.Ring (factor_antitone)

variable {S : LatticeFamily} {Q : FieldLaw 2} {Δ η c C r : ℝ}

private theorem quarter (hu : Δ ≤ 3/4) (hr : 0 < r) :
    factor Δ (r/4) ≤ 16 * factor Δ r := by
  have ht : (4:ℝ) ^ (2 * Δ) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show 2 * Δ ≤ 2 by linarith only [hu])).trans_eq (by norm_num)
  rw [factor,Real.div_rpow hr.le (by norm_num),neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    div_inv_eq_mul,factor,neg_mul,mul_comm (r ^ _)]
  exact mul_le_mul_of_nonneg_right ht (Real.rpow_pos_of_pos hr _).le

theorem sample (hg : Reheat.Growth η c C) (hη : 0 < η) (hc' : 0 < c)
    (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) (ht : Scales Q Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (componentKernel Q) Δ) :
    ∃ ν z c u, Sample ν z (componentKernel Q) Δ c u := by
  obtain ⟨b,a,z,h⟩ := hQ
  obtain ⟨u,k,R,hi,hk,hR,hs⟩ := Grid.select h.fine
  let A : Spacing := ⟨R,hR⟩
  have hd : 0 < Δ := by linarith only [hl]
  have hr := Grid.subsequence h hk.tendsto_atTop
  have hw := Grid.reading hr hS ht hc hi (R := A) hs
  have hm : Tendsto (fun i => (2 : ℝ) ^ (u i) * m (b (k i))) atTop (𝓝 0) := by
    have hh := hs.mul hr.mass
    rw [mul_zero] at hh
    refine hh.congr fun i => ?_
    simp only [Function.comp_apply,unit,div_inv_eq_mul]
    have ha : 0 < (a (k i)).val := (a (k i)).property
    field_simp
  refine ⟨Grid.state u (b ∘ k),Grid.physical u (z ∘ k) (Grid.amplitude A Δ),
    (Real.sqrt 2)⁻¹,u,hw.late,?_,by positivity,?_⟩
  · refine ⟨hw.free,fun {_ _} => factor_antitone hd,fun {_ _} => factor_antitone hd,
      fun _ => le_rfl, fun {_} => quarter hu,?_,?_,?_,fun {_} => hw.edge hu,
      fun {_ _} hx {_} => hw.near hx,hw.row hg hη hc' (b := b ∘ k) (Grid.row hi (b ∘ k)) hm hd⟩
    · exact tendsto_rpow_neg_nhdsGT_zero (by linarith only [hd] : -2*Δ < 0)
    · intro t ht
      refine ⟨t,ht,le_rfl,?_⟩
      intro s hs hst
      exact (factor_antitone hd (by positivity : 0 < s/4)
        (by linarith only [hst] : s/4 ≤ t)).trans (quarter hu hs)
    intro t ht
    exact Real.continuousAt_rpow_const t _ (Or.inl ht.ne')
  intro v hv n l x hx y hy
  exact Grid.spin hr hS hc hi (R := A) hs hv l hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
