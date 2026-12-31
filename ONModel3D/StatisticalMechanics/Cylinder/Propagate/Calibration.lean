module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Origin.Geometric
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
import Mathlib.Tactic

/-! At twice the width the upper endpoint corresponds to a field in the
original upper interval. Geometric summation therefore gives a rate of
approach to the measured bulk stiffness on each transverse axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter Shape
open Excess (upper)
open Stiffness.Slab (fieldStiffness)
open scoped Topology

def Calibrated (N : ℕ+) (β ρ m d : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ L in widths, ∀ j : Fin N, j ≠ 0 →
    |fieldStiffness β 0 j (Shape.field L ρ m (upper d L)) - ρ| ≤
      C * (L.val:ℝ)^(-d/2)

variable {N : ℕ+} {β ρ m d : ℝ}

private theorem endpoint_limit (hρ : 0 < ρ) (hm : 0 < m) (hd : d < 1/1000) :
    Tendsto (fun L => Shape.field L ρ m (upper d L)) widths (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun L =>
    field_pos L hρ hm (Excess.upper_pos _ _)⟩
  have h := ((tendsto_rpow_neg_atTop (by linarith only [hd] : 0 < 2-d)).comp
    Skew.width_limit).const_mul (ρ/m)
  rw [mul_zero] at h
  refine h.congr fun L => ?_
  have hl := width_pos L
  rw [Function.comp_apply, neg_sub, Real.rpow_sub hl, Real.rpow_ofNat, Shape.field, upper]
  field_simp

private theorem endpoint_pair (hd : 0 < d) (hd' : d < 1/1000) (L : ℕ+) :
    upper d (2*L) / 4 ∈ Set.Icc (upper d L / 4) (upper d L) :=
  ⟨div_le_div_of_nonneg_right (Excess.upper_double hd L) (by norm_num),
    by linarith only [upper_twice_le (by linarith only [hd'] : d ≤ 1) L,Excess.upper_pos d L]⟩

theorem calibrated (hρ : 0 < ρ) (hm : 0 < m) (hd : 0 < d) (hd' : d < 1/1000)
    (hB : BulkLimit N β ρ)
    (hj : ∃ C > (0:ℝ), ∀ᶠ L in widths, ∀ j : Fin N, j ≠ 0 →
      ∀ x ∈ Set.Icc (upper d L/4) (upper d L),
        |fieldStiffness β 0 j (Shape.field L ρ m (upper d L)) -
          fieldStiffness β 0 j (Shape.field L ρ m x)| ≤ C * (L.val:ℝ)^(-d/2)) :
    Calibrated N β ρ m d := by
  obtain ⟨C,hC,h⟩ := hj
  have ha (j : {i : Fin N // i ≠ 0}) :
      ∃ K > (0:ℝ), ∀ᶠ L in widths,
        |fieldStiffness β 0 j.val (Shape.field L ρ m (upper d L)) - ρ| ≤
          K * (L.val:ℝ)^(-d/2) := by
    have hl := (hB j.val j.property).comp (endpoint_limit hρ hm hd')
    simp only [neg_div]
    refine Origin.geometric (half_pos hd) hl hC ?_
    filter_upwards [h] with L hL
    have hs := hL j.val j.property _ (endpoint_pair hd hd' L)
    have he : Shape.field (2*L) ρ m (upper d (2*L)) =
        Shape.field L ρ m (upper d (2*L) / 4) := by
      rw [← Excess.field_double L ρ m (upper d (2*L) / 4), mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    simpa only [Function.comp_apply,he,neg_div,abs_sub_comm] using hs
  choose K hK hL using ha
  have hs : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => (hK j).le
  refine ⟨1 + ∑ j, K j,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hL] with L hb j hj'
  refine (hb ⟨j,hj'⟩).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (Finset.single_le_sum (f := K) (fun i _ => (hK i).le) (Finset.mem_univ _)).trans
    (le_add_of_nonneg_left zero_le_one)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
end
