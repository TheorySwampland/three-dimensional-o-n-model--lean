module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Bound

/-! # Freezing the report fraction at a fixed physical distance

On the same wall at distance ρ, compare every width down to the
actual report mesh. The last comparison stops exactly at ε. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete.Change
open scoped Topology

variable {ν : Grid.Law} {k n L : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H p α κ ρ t v ε δ G T τ : ℝ}

private theorem wall (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    1 ≤ 4/ρ ∧ ∀ᶠ n : ℕ in atTop,
      (⌊ρ*n⌋₊ : ℝ) ≤ 4/ρ * (2*n:ℕ) ∧ ((2*n:ℕ):ℝ) ≤ 4/ρ * ⌊ρ*n⌋₊ := by
  have hT : 1 ≤ 4/ρ := (le_div_iff₀ hρ).mpr (by linarith only [hu])
  refine ⟨hT,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ρ)] with n hn
  have hi := (div_le_iff₀ hρ).mp hn
  rw [mul_comm] at hi
  have hf := Nat.div_two_lt_floor hi
  push_cast
  constructor
  · refine (Nat.floor_le (by positivity : 0 ≤ ρ*n)).trans ?_
    exact mul_le_mul (hu.trans hT) (by linarith : (n:ℝ) ≤ 2*n) (by positivity) (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
  linarith only [hf]

private theorem chain {D : ℝ} (f : ℝ → Selection.Observation.Estimate.Discrete.Raw)
    (ht : 0 < t) (hlow : t ≤ ε) (hδ : 0 < δ) (hD : 0 ≤ D)
    (data : ∀ u : ℝ, t ≤ u → u ≤ ε → TensorData (f u))
    (cost : ∀ u v : ℝ, t ≤ u → u ≤ v → v ≤ 2*u → v ≤ ε → total (f u - f v) L ≤ D * u^δ) :
    total (f t - f ε) L ≤ (D + D / (2^δ-1)) * ε^δ := by
  rw [add_mul]
  refine doublings (fun t => total (f t - f ε) L) ht hlow hδ hD ?_ ?_
  · intro t hl hh
    have hlt : t ≤ 2*t := by linarith only [ht.trans_le hl]
    refine ((data t hl (hlt.trans hh)).total_chain (data (2*t) (hl.trans hlt) hh)
      (data ε hlow le_rfl) L).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl (cost t (2*t) hl hlt le_rfl hh)
  intro t hl hh ht'
  exact (cost t ε hl ht' (by linarith only [hh]) le_rfl).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ht.le.trans hl) ht' hδ.le) hD)

theorem compare (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let U := Net.reading W ν Y k
      total (reading U (reportScale α κ) A n - atWidth U A n ε) ⌊ρ*n⌋₊ ≤ B * ε^δ := by
  obtain ⟨δ,G,τ,M,hδ,hG,hτ,hM,hb⟩ := hU
  obtain ⟨σ,hσ,hg⟩ := hr
  obtain ⟨hT,hwall⟩ := wall hρ hu
  let T := 4/ρ
  let D := 2 * G * T^27
  have hD : 0 < D := by unfold D T; positivity
  have h₂ := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hδ)
  refine ⟨δ,D + D / (2^δ-1),hδ,by positivity,?_⟩
  have hlim := (Response.Coarse.tendsto_spacing.rpow_const (Or.inr hδ.le)).const_mul T
  rw [Real.zero_rpow hδ.ne',mul_zero] at hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hτ),mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hσ),
    hlim.eventually_le_const hτ] with ε hε hε₁ he he' hsmall
  have htiny := (reportScale_bound hp.alpha hp.kappa).tendsto_zero.eventually_le_const
    (show 0 < ε from hε)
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
    refine step hν hk hA hn ht' hv' (hu'.trans hε₁) hv''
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
  exact chain f ht hlow hδ hD.le data cost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width
end
