module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The terminal prediction wall fits inside one eighth of
the nominal aperture. Both a scalar and a spin can be charged
at the larger cubic price, uniformly over every fixed radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Price (Hole)
open Stress.Fixed Critical
open Peak.Wall (terminal tendsto_terminal)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {X : ℕ → Observable} {r : ℝ}

theorem cubic (h : Setup u F ν X) :
    ∃ Q > (0:ℝ), ∀ b ∈ Ioc (0:ℝ) 1, ∀ k : Mixed.Symbol,
      Priced ↑u (fun i => ⌊b * terminal (F i).t⌋₊)
        (fun i => Mixed.slot (F i).ν (F i).t (X i) k) (Q/b^3) := by
  obtain ⟨A,hA,ha⟩ := h.price
  obtain ⟨β,hβ,D,hD,hd⟩ := Mixed.magnetic_price (u := u) h.free
  refine ⟨max A D,hA.trans_le (le_max_left ..),fun b hb k => ?_⟩
  have hp := hb.1
  cases k with
  | none =>
    filter_upwards [ha b hp] with i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.trans (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))⟩
  | some k =>
    filter_upwards [hd h.top k b hb] with i hi
    rw [h.state i]
    have he : b^(-β) ≤ (b^3)⁻¹ := by
      rw [← Real.rpow_natCast,← Real.rpow_neg hp.le]
      exact rpow_le_rpow_of_exponent_ge hp hb.2 (by push_cast; linarith only [hβ.2])
    refine ⟨hi.1,hi.2.1,hi.2.2.trans ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul (le_max_right ..) he (by positivity) (hA.le.trans (le_max_left ..))

theorem placed (h : Setup u F ν X) (p : ℕ → Site) :
    ∃ Q > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, ∀ k : Mixed.Symbol, ∀ᶠ i in u, ∃ q : Hole,
      q.x = p i ∧ q.X = Mixed.slot (F i).ν (F i).t (X i) k ∧
      (F i).Fits q (r/8) ∧ q.charge ≤ Q/(r/128)^3 := by
  obtain ⟨Q,hQ,hq⟩ := cubic h
  refine ⟨Q,hQ,fun r hr k => ?_⟩
  have hb : r/128 ∈ Ioc (0:ℝ) 1 :=
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have ht := ((Gap.fraction_grows tendsto_id hb.1).comp
    (tendsto_terminal.comp h.top)).eventually_ge_atTop 5
  have hs := h.limit.add (tendsto_exp_neg_atTop_nhds_zero.comp h.top)
  rw [add_zero] at hs
  filter_upwards [hq _ hb k,ht,hs.eventually_le_const
    (by linarith only [hr.1] : 0 < r/16)] with i hi hi' hj
  let n := ⌊r/128 * terminal (F i).t⌋₊
  let q : Hole := ⟨p i,n,_,hi',hi.1,hi.2.1⟩
  refine ⟨q,rfl,rfl,?_,hi.2.2⟩
  have he : (n:ℝ) ≤ r/128 * exp (F i).t :=
    (Nat.floor_le (mul_nonneg hb.1.le (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) hb.1.le)
  have hn : 8*(n:ℝ)/exp (F i).t ≤ r/16 :=
    (div_le_iff₀ (exp_pos _)).mpr (by linarith only [he])
  change 8*(n:ℝ)/exp (F i).t + ((F i).ρ + exp (-(F i).t)) ≤ r/8
  change (F i).ρ + exp (-(F i).t) ≤ r/16 at hj
  linarith only [hj,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation
end
