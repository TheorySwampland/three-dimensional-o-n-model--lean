module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Definition

/-! The guard strip is wider than the displacement from a lattice site
to any point of its unit cube, in grid coordinates. Consequently the row
has exact support in its own sensor cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Critical StatisticalMechanics NonGaussian

namespace Pulse.Cell

variable {N : Nets} {r : ℕ} {ω : Nets.Sample} {i : Nets.Label} {x : Site}

def coordinate (N : Nets) (ω : Nets.Sample) (i : Nets.Label) (y : Point 2) : Point 2 :=
  (N.frame ω.1 i.1).symm (y - N.point ω i)

theorem coordinate_sub (N : Nets) (ω : Nets.Sample) (i : Nets.Label) (y : Point 2) :
    coordinate N ω i y =
      ((N.frame ω.1 i.1).symm y - (Nets.side ω i.1).1.1) - embed i.2 := by
  rw [coordinate,Nets.point,Frame.position,map_sub,LinearEquiv.symm_apply_apply,sub_sub]

theorem density_eq (N : Nets) (ω : Nets.Sample) (i : Nets.Label) (y : Point 2) :
    density N ω i y = (Grid.Window.standard N.k N.hk).value (coordinate N ω i y) := by
  change (Grid.Window.standard N.k N.hk).value
    (Grid.turn ω.1⁻¹ ((N.k / N.length i.1) • (y - N.point ω i))) =
      (Grid.Window.standard N.k N.hk).value
        ((N.length i.1 / N.k)⁻¹ • Grid.turn ω.1⁻¹ (y - N.point ω i))
  rw [Grid.turn_smul,inv_div]

theorem coordinate_nearest :
    coordinate N ω i (Grid.embed x) ∈ cell ↔ Block.nearestSite N ω i.1 x = i.2 := by
  rw [coordinate_sub,← nearest_zero_iff,sub_eq_add_neg _ (embed i.2),← map_neg,
    nearest_add,← sub_eq_add_neg,sub_eq_zero]
  rfl

theorem coordinate_support {y : Point 2} (h : density N ω i y ≠ 0) :
    ‖coordinate N ω i y‖ ≤ 1/2 - (N.k : ℝ)⁻¹ / 2 := by
  rw [density_eq] at h
  have hp : Grid.Window.plateau N.k N.hk (coordinate N ω i y) ≠ 0 :=
    right_ne_zero_of_mul h
  have hs := Grid.Window.plateau_support N.k N.hk (subset_tsupport _ hp)
  rwa [Metric.mem_closedBall,dist_zero_right] at hs

theorem relative_error (h : 4 * (N.k : ℝ) ^ 2 ≤ N.length i.1)
    {t : Point 2} (ht : ‖t‖ ≤ 1/2) :
    ‖(N.frame ω.1 i.1).symm t‖ ≤ (N.k : ℝ)⁻¹ / 4 := by
  have hk : 0 < (N.k : ℝ) := Nat.cast_pos.mpr N.k_pos
  have hs : 4 * (N.k : ℝ) ≤ spacing N i := by
    rw [spacing,le_div_iff₀ hk]
    linarith only [h]
  change ‖(spacing N i)⁻¹ • Grid.turn ω.1⁻¹ t‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (spacing_pos N i)).le]
  refine (mul_le_of_le_one_right (inv_pos.mpr (spacing_pos N i)).le
    ((Grid.turn_le _ _).trans (by linarith only [ht]))).trans ?_
  have he := one_div_le_one_div_of_le (by positivity) hs
  rwa [one_div,one_div,mul_inv_rev,← div_eq_mul_inv] at he

theorem sensor_of_support (h : 4 * (N.k : ℝ)^2 ≤ N.length i.1)
    {t : Point 2} (ht : ‖t‖ ≤ 1 / 2) (hp : density N ω i (Grid.embed x + t) ≠ 0) :
    Block.nearestSite N ω i.1 x = i.2 := by
  have he := relative_error (ω := ω) h ht
  have hn := coordinate_support hp
  have hc : ‖coordinate N ω i (Grid.embed x)‖ < 1/2 := by
    rw [show coordinate N ω i (Grid.embed x) =
      coordinate N ω i (Grid.embed x + t) - (N.frame ω.1 i.1).symm t by
        rw [coordinate,coordinate,← map_sub,show Grid.embed x + t - N.point ω i - t =
          Grid.embed x - N.point ω i by abel]]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith only [he,hn,inv_pos.mpr (Nat.cast_pos.mpr N.k_pos : 0 < (N.k:ℝ))]
  refine coordinate_nearest.mp (mem_cell.mpr fun j => ?_)
  have hj := (norm_le_pi_norm _ j).trans_lt hc
  rw [Real.norm_eq_abs,abs_lt] at hj
  exact ⟨by linarith [hj.1],hj.2⟩

theorem phi_support (h : 4 * (N.k : ℝ)^2 ≤ N.length i.1)
    (hp : phi N ω i x ≠ 0) : Block.nearestSite N ω i.1 x = i.2 := by
  by_contra hn
  apply hp
  have he : (∫ t in Response.Cell.cube, density N ω i (Grid.embed x + t)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [Response.Cell.cube,Metric.mem_closedBall,dist_zero_right] at ht
    exact Classical.byContradiction fun h' => hn (sensor_of_support h ht h')
  rw [phi,he,mul_zero]

theorem weight_eq (ν : Grid.Law) (ω : Nets.Sample) (i : Nets.Label) (x : Site)
    {u : ℝ} (hu : 0 ≤ u) :
    (Grid.Window.standard N.k N.hk).weight ν N.k (N.length i.1) ω.1 u
      (N.point ω i) none x = phi N ω i x * Real.sqrt (u / boxSum ν (2 * ⌊N.length i.1⌋₊)) := by
  have h := pow_nonneg (N.length_pos i.1).le 3
  rw [Grid.Window.weight,phi,spacing,div_pow,Grid.normalization,Real.sqrt_mul h,
    Real.sqrt_div h, Real.sqrt_div hu, inv_div, mul_inv]
  unfold density
  ring

theorem channel (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (i : Nets.Label)
    (h : 4 * (N.k : ℝ)^2 ≤ N.length i.1) {u : ℝ} (hu : 0 ≤ u)
    (j : Fin 2) (σ : SpinConfiguration 2) :
    (Grid.Window.standard N.k N.hk).channel ν r N.k (N.length i.1) ω.1 u
      (N.point ω i) none j σ =
      ∑ x ∈ sites N r ω i, phi N ω i x *
        (Real.sqrt (u / boxSum ν (2 * ⌊N.length i.1⌋₊)) * (σ x).val j) := by
  rw [Grid.Window.channel,Signal.field,sites,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  rw [weight_eq ν ω i x hu,mul_assoc]
  split
  · rfl
  · rename_i hn
    rw [not_not.mp (mt (phi_support h) hn),zero_mul]

end Pulse.Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
