module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On any fixed compact curvature and radius range, a single
constant controls all the sampled response operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

open Final.Moment (depth mixedScale)

def Tight (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
    ∀ r : Rates, s.Room r δ C₀ → ∀ H ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ),
      ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
        let F := s.frame r z.L z.R z.j
        let w := s.window r z.L z.R z.j
        ∀ {P : Tile} {B}, Patch P.double B → B = Source.Gate.scale P.t P.s P.u P.center → P.Band H →
          Tile.FixedBound P F w B (Patch.mark P B) (C*s.size z^2)

def fixedCost (H C K : ℝ) := K * (H^2 * (exp 1*(1+H^3)+H) * (C*(H^2)^C))

theorem fixedCost_pos {H : ℝ} (hh : 1 ≤ H) (hc : 1 ≤ C) (hk : 1 ≤ K) :
    0 < fixedCost H C K := by
  have ha := zero_lt_one.trans_le hh
  have hb := zero_lt_one.trans_le hc
  have hd := zero_lt_one.trans_le hk
  unfold fixedCost
  positivity

theorem tight_cost {P : Tile} {H a : ℝ}
    (h : P.Band H) (e : Patch P B) (hs : B = Source.Gate.scale P.t P.s P.u P.center)
    (hc : 1 ≤ C) (hk : 1 ≤ K) (he : 0 < ε) :
    Cost m C K ε 1 a B P (fixedCost H C K * a^2) := by
  intro v hv
  have hp := h.positive
  have hC := zero_lt_one.trans_le hc
  have hK := zero_lt_one.trans_le hk
  have hB := e.unit
  have hw := width_pos e.curve
  have hl := one_pos.trans_le (Profile.span_one e.curve)
  have hi := h.scale_inv e hs
  have hu := hs.le.trans h.scale_upper
  have hd : 1 ≤ depth P.originAt := le_add_of_nonneg_right (norm_nonneg _)
  have ha := Real.rpow_le_one_of_one_le_of_nonpos hd
    (show -3-ε ≤ 0 by linarith only [he])
  have h₁ := Real.rpow_le_one hw.le h.width_bounds.2 (by norm_num : (0:ℝ) ≤ 21/10)
  have h₂ := Real.rpow_le_rpow hl.le h.span_le hC.le
  refine hv.1.trans ((mul_le_of_le_one_right (by unfold mixedScale; positivity) ha).trans ?_)
  unfold mixedScale fixedCost
  rw [Real.rpow_one,Real.rpow_neg_one,← inv_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_pos.mpr hB).le hi 2) (sq_nonneg a))
        h₁ (by positivity) (by positivity))
      (add_le_add hu hi) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left h₂ hC.le) (by positivity) (by positivity)) hK.le).trans_eq ?_
  ring

theorem depth_large (s : Scene hν hS hp) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    s.Deep (fun z => b ≤ a*s.depth z.L z.R z.j/100) := by
  apply s.deep
  intro z hz ht _
  have hh := Peak.Curvature.tendsto_atStep hz ht
  filter_upwards [hh.eventually_ge_atTop (b*100/a)] with i hi
  rw [div_le_iff₀ ha,mul_comm _ a] at hi
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr hi

theorem tight (h : FixedPrices s) : Tight s := by
  obtain ⟨δ,hδ,C₀,h₀,ε,hε,C,hC,h⟩ := h
  obtain ⟨O,ho,hf,h⟩ := h 0
  refine ⟨δ,hδ,C₀,h₀,O,ho,hf,?_⟩
  intro r hr H hh
  obtain ⟨K,hK,N,ξ,hξ,h⟩ := h 1 one_pos r hr
  obtain ⟨η,hη,M,hM⟩ := depth_large s hr.field.1 (log (exp 1*(1+H^3)))
  refine ⟨_,fixedCost_pos hh hC hK,max N M,min ξ η,lt_min hξ hη,?_⟩
  intro z hz hu hn hx F w P B e hs hb
  have he := hM z hz ((le_max_right ..).trans hn) (hx.trans (min_le_right ..))
  exact h z hz hu ((le_max_left ..).trans hn) (hx.trans (min_le_left ..)) e hs (hb.range (Tile.single e) hs he) _
    (tight_cost hb (Tile.single e) hs hC hK hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
