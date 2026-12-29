module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Vector

/-! # Support for both mesh fractions

The translated report and its two neighboring evaluations fit together
in a ball of arbitrarily small fixed radius in physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k n L : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H p α κ ρ t v ε δ G T τ : ℝ}

private theorem fits_wall (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n : ℕ, 8 ≤ (n:ℝ) * t →
      support (fun _ => t) 102 A n + 1 ≤ ⌊ρ*n⌋₊ := by
  have hd := zero_lt_one.trans_le (ratio_one (by norm_num : (102:ℝ) ≤ 102) 0)
  have hs := (Response.Coarse.width_tends A).eventually_le_const
    (by positivity : 0 < ρ / ratio 102 0)
  filter_upwards [Response.Coarse.positive,Response.Coarse.small,hs] with t ht ht' hw n hℓ
  let g := fun _ : ℕ => t
  change 8 ≤ length g n at hℓ
  have hM : 1 ≤ depth A (g n) := depth_one hA ht ht'
  have he : 0 < support g 102 A n := Nat.cast_pos.mp
    ((by positivity : 0 < length g n).trans_le
      (support_le (le_refl 102) hM hℓ))
  have hmargin : g n * depth A (g n) ≤ ρ / ratio 102 0 := hw
  have hr : reach 0 (support g 102 A n) ≤ ⌊ρ*n⌋₊ := by
    apply Nat.le_floor
    refine (reach_le (le_refl 102) hM hℓ 0).trans ?_
    rw [length,mul_assoc (n:ℝ),mul_left_comm,mul_comm ρ]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hd).mp hmargin) (Nat.cast_nonneg _)
  have hl := (reach_lower 0 (support g 102 A n)).1
  change support g 102 A n + 1 ≤ _
  omega

theorem local_width (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n : ℕ, 8 ≤ (n:ℝ)*t →
      ∀ j, InBox ν ⌊ρ*n⌋₊ (divergence (atWidth (Net.reading W ν Y k) A n t) j) := by
  filter_upwards [Response.Coarse.positive,Response.Coarse.small,fits_wall hA hρ]
    with t ht ht' hw n hℓ j
  let g : ℕ → ℝ := fun _ => t
  have hM : 1 ≤ depth A (g n) := depth_one hA ht ht'
  have hl : 4 ≤ length g n := by change 4 ≤ (n:ℝ)*t; linarith only [hℓ]
  have hx := sample_local hν W Y hk hl hM (le_refl 102)
  have hy := sample_translates hν W Y hk hl hM (le_refl 102)
  have hr : radius g n ≤ reportRadius g 102 A n :=
    radius_le hM ht ht' (by norm_num : (1:ℝ) ≤ 102)
  refine (divergence_support hν (hy.smooth_local hx (radius g n)) j).enlarge ?_
  have hf : 2 * reportRadius g 102 A n + 1 ≤ ⌊ρ*n⌋₊ := hw n hℓ
  omega

theorem support_fixed (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let U := Net.reading W ν Y k
      ∀ j, InBox ν ⌊ρ*n⌋₊ (divergence (atWidth U A n ε) j) := by
  filter_upwards [local_width (W := W) (Y := Y) hν hk hA hρ,Response.Coarse.positive]
    with ε he hε
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hε).eventually_ge_atTop 8]
    with n hn
  exact he n hn

theorem support (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let U := Net.reading W ν Y k
      ∀ j, InBox ν ⌊ρ*n⌋₊
        (divergence (reading U (reportScale α κ) A n - atWidth U A n ε) j) := by
  have hg := tendsto_nhdsWithin_iff.mpr
    ⟨(reportScale_bound hp.alpha hp.kappa).tendsto_zero,
      (Eventually.of_forall fun n => reportScale_pos α κ n : ∀ᶠ n in atTop,
        reportScale α κ n ∈ Set.Ioi (0:ℝ))⟩
  filter_upwards [support_fixed (W := W) (Y := Y) hν hk hA hρ] with ε he
  filter_upwards [he,hg.eventually (local_width (W := W) (Y := Y) hν hk hA hρ),
    hp.length.eventually_ge_atTop 8] with n hn hd hl
  intro U j
  rw [divergence_sub,reading_width]
  exact (hd n hl j).sub (hn j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width
end
