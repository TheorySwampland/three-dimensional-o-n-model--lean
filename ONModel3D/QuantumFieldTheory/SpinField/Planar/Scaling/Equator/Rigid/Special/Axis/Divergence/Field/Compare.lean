module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Width
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width

/-! The comparison of a fixed width with the vanishing width of the lattice
report, with the mirror distance ρ explicit: the bound grows at most like a
fixed power of 1/ρ, and the width may be as large as a power of ρ. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k : ℕ} {W : Grid.Window} {Y : Grid.Marks} {A C γ c H p α κ : ℝ}

theorem compare_explicit (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p) :
    ∃ δ G τ : ℝ, 0 < δ ∧ 0 < G ∧ 0 < τ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε ≤ τ → 4/ρ * ε^δ ≤ τ →
      ∀ᶠ n : ℕ in atTop,
      let U := Net.reading W ν Y k
      total (reading U (reportScale α κ) A n - atWidth U A n ε) ⌊ρ*n⌋₊ ≤ G * (4/ρ)^27 * ε^δ := by
  obtain ⟨δ,G,τ,M,hδ,hG,hτ,hM,hb⟩ := hU
  obtain ⟨σ,hσ,hg⟩ := hr
  have h₂ := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hδ)
  refine ⟨δ,2*G*(1+1/(2^δ-1)),min τ σ,hδ,by positivity,lt_min hτ hσ,?_⟩
  intro ρ hρ hu ε hε hε₁ he₀ hsmall₀
  obtain ⟨he,he'⟩ := le_min_iff.mp he₀
  have hsmall := hsmall₀.trans (min_le_left τ σ)
  obtain ⟨hT,hwall⟩ := Pair.Width.wall hρ hu
  let T := 4/ρ
  let D := 2 * G * T^27
  have hD : 0 < D := by unfold D T; positivity
  have htiny := (reportScale_bound hp.alpha hp.kappa).tendsto_zero.eventually_le_const hε
  filter_upwards [eventually_gt_atTop 0,hp.length.eventually_ge_atTop M,htiny,
    eventually_forall_ge_atTop.mpr hg,hwall] with n hn hℓ hlow hN hw
  let f := atWidth (Net.reading W ν Y k) A n
  let L := ⌊ρ*n⌋₊
  have ht := reportScale_pos α κ n
  have hv (t : ℝ) (hl : reportScale α κ n ≤ t) : M ≤ n*t :=
    hℓ.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  have data (t : ℝ) (hl : reportScale α κ n ≤ t) (ht' : t ≤ ε) : TensorData (f t) :=
    width_data hν W Y hk hA (ht.trans_le hl) (ht'.trans hε₁)
      ((by linarith only [hM] : (4:ℝ) ≤ M).trans (hv t hl))
  have cost (t v : ℝ) (hl : reportScale α κ n ≤ t) (hv' : t ≤ v)
      (hv'' : v ≤ 2*t) (hu' : v ≤ ε) : total (f t - f v) L ≤ D * t^δ := by
    have ht' := ht.trans_le hl
    have hs := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht'.le (hv'.trans hu') hδ.le) (show 0 ≤ T by unfold T; positivity)
    refine Pair.Width.step hν hk hA hn ht' hv' (hu'.trans hε₁) hv''
      ((by linarith only [hM] : (4:ℝ) ≤ M).trans (hv t hl)) hT hw.1 hw.2 (hs.trans hsmall) ?_
    intro g hadj hgt
    have hm : n ≤ 2*n := by omega
    have hmono := decreasing hp.alpha hp.kappa hn hm
    have hroot := hN (2*n) hm n g hadj ((hmono.trans hl).trans_eq hgt.symm)
      (hgt.trans_le ((hv'.trans hu').trans he'))
    refine hb n (2*n) g hadj ?_ (hgt.trans_le ((hv'.trans hu').trans he)) hroot
    rw [length,hgt]
    exact (hv t hl).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) ht'.le)
  dsimp only
  rw [reading_width]
  refine (Pair.Width.chain f ht hlow hδ hD.le data cost).trans_eq ?_
  unfold D T
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
