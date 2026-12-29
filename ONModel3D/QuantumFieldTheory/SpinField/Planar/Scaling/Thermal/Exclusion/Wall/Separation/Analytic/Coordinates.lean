module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Radii

/-! Lattice positions in physical units. A strict limiting gap in
space gives disjoint enlarged boxes, even if the points are rounded
using different conventions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed.Gap.Compact (ApartAt)

variable {ι : Type*} {m : ℕ} {l : Filter ι} {N : ι → ℕ}
    {x : ι → Fin m → Site} {y : Fin m → Point 2} {s : Fin m → ℝ}

def scale (n : ℕ) (u : Site) : Point 2 := fun j => (u j:ℝ)/n

def grid (n : ℕ) (y : Point 2) : Site := fun j => ⌊y j*n⌋

theorem scale_grid (hn : Tendsto N l atTop) (y : Point 2) :
    Tendsto (fun i => scale (N i) (grid (N i) y)) l (𝓝 y) :=
  tendsto_pi_nhds.mpr fun j => Walk.rounded (tendsto_natCast_atTop_atTop.comp hn) (y j)

theorem scale_dist (n : ℕ) (u v : Site) :
    dist (scale n u) (scale n v) ≤ dist u v / n := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Pi.sub_apply,Real.norm_eq_abs,scale,scale,← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
  have he := norm_le_pi_norm (u-v) j
  rw [Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub] at he
  exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)

theorem scaled_apart (hn : Tendsto N l atTop)
    (hp : ∀ k, 0 < s k)
    (hs : Pairwise fun a b => 10 * (s a + s b) < dist (y a) (y b))
    (hx : ∀ k, Tendsto (fun i => scale (N i) (x i k)) l (𝓝 (y k))) :
    ∀ᶠ i in l, ApartAt (x i) (fun k => ⌊s k*N i⌋₊) := by
  unfold ApartAt Pairwise
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  by_cases he : a = b
  · exact .of_forall fun _ h => (h he).elim
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    ((hx a).dist (hx b)).eventually_const_lt (hs he)] with i hi hh _
  have hu := (lt_div_iff₀ (show 0 < (N i:ℝ) by exact_mod_cast hi)).mp (hh.trans_le (scale_dist ..))
  have hf (k) := Nat.floor_le (mul_nonneg (hp k).le (Nat.cast_nonneg (α := ℝ) (N i)))
  linarith only [hu,hf a,hf b]

theorem scaled_steps (hn : Tendsto N l atTop) (hp : ∀ k, 0 < s k) :
    ∀ᶠ i in l, ∀ k, 2 ≤ ⌊s k*N i⌋₊ :=
  eventually_all.mpr fun k => ((tendsto_nat_floor_mul_atTop _ (hp k)).comp hn).eventually_ge_atTop 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
