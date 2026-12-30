module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Chain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The report with vanishing width read at two comparable lattice scales. The
difference vanishes on every wall at a fixed ratio. -/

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

variable {ν : Grid.Law} {k : ℕ} {W : Grid.Window} {Y : Grid.Marks} {A C γ c H b α κ : ℝ}

/-- The report with the vanishing width at the lattice scale n. -/
@[expose] def finest (W : Grid.Window) (ν : Grid.Law) (Y : Grid.Marks) (k : ℕ) (A α κ : ℝ) (n : ℕ) : Raw :=
  reading (Net.reading W ν Y k) (reportScale α κ) A n

theorem finest_data (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ) :
    ∀ᶠ n : ℕ in atTop, TensorData (finest W ν Y k A α κ n) := by
  filter_upwards [hp.length.eventually_ge_atTop 4] with n hn
  rw [finest,reading_width]
  exact width_data hν W Y hk hA (reportScale_pos α κ n) (reportScale_le_one α κ n) hn

private theorem near (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A)
    (hp : Parameters α κ) (hU : Uniform ν (Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H b) {T : ℝ} (hT : 1 ≤ T) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ m L : ℕ, n ≤ m → (m:ℝ) ≤ T*n → (L:ℝ) ≤ T*n → (m:ℝ) ≤ T*L →
      total (finest W ν Y k A α κ m - finest W ν Y k A α κ n) L ≤ e := by
  obtain ⟨δ,G,τ,M,hδ,hG,hτ,_,hb⟩ := hU
  obtain ⟨σ,hσ,hg⟩ := hr
  have h₀ := (reportScale_bound hp.alpha hp.kappa).tendsto_zero
  have h₁ := h₀.rpow_const (Or.inr hδ.le)
  rw [Real.zero_rpow hδ.ne'] at h₁
  have h₂ := h₁.const_mul T
  have h₃ := h₁.const_mul (2*G*T^28)
  rw [mul_zero] at h₂ h₃
  have hs : ∀ᶠ n : ℕ in atTop, ∀ i ≥ n, ∀ j : ℕ, i ≤ j → j ≤ 2*i →
      Nearby (Net.reading W ν Y k) (reportScale α κ) A δ G τ i j := by
    have hsmall := ((h₀.eventually_le_const hτ).and (h₀.eventually_le_const hσ)).and
      ((hp.length.eventually_ge_atTop M).and hg)
    filter_upwards [eventually_forall_ge_atTop.mpr hp.adjacent,eventually_forall_ge_atTop.mpr hsmall]
      with n hadj hs i hi j hij hj
    obtain ⟨⟨c₁,c₂⟩,c₃,c₄⟩ := hs j (hi.trans hij)
    have ha := hadj i hi j hij hj
    exact hb i j _ ha c₃ c₁ (c₄ i _ ha le_rfl c₂)
  filter_upwards [hs,eventually_forall_ge_atTop.mpr (finest_data (W := W) (Y := Y) hν hk hA hp),
    h₂.eventually_le_const hτ,h₃.eventually_le_const he,eventually_gt_atTop 0]
    with n hs hf c₁ c₂ hn m L hnm hm hL hL'
  exact (chain hp hδ hG hn hnm hf hs hT hm hL hL' c₁).trans c₂

/-- The finest report at the scale ρ n may be replaced by the one at n. -/
theorem finest_shift (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A)
    (hp : Parameters α κ) (hU : Uniform ν (Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H b) {ρ : ℝ} (hρ : 0 < ρ) (j : Fin 3) :
    Tendsto (fun n : ℕ => (n:ℝ)^4 * Shell.mirror ν (divergence
      (finest W ν Y k A α κ ⌊ρ*n⌋₊ - finest W ν Y k A α κ n) j) ⌊ρ*n⌋₊) atTop (𝓝 0) := by
  obtain ⟨J,hJ,hb⟩ := Shell.mirror_bound_of_twist hν Current.bounded_twist
  let T := ρ + 32/ρ + 32
  have h32 : 0 < 32/ρ := by positivity
  have hT : 1 ≤ T := by unfold T; linarith
  have hρ' : 0 < ρ/16 := by positivity
  have hfl : Tendsto (fun n : ℕ => ⌊ρ*n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  have hg := tendsto_nhdsWithin_iff.mpr
    ⟨(reportScale_bound hp.alpha hp.kappa).tendsto_zero,
      (Eventually.of_forall fun n => reportScale_pos α κ n : ∀ᶠ n in atTop,
        reportScale α κ n ∈ Set.Ioi (0:ℝ))⟩
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  let e' := e / (2 * (J*(32/ρ)^4))
  have he' : 0 < e' := by unfold e'; positivity
  have h₁ := near (W := W) (Y := Y) hν hk hA hp hU hr hT he'
  filter_upwards [h₁,hfl.eventually h₁,Pair.Width.interior hρ,
    hg.eventually (Pair.Width.local_width (W := W) (Y := Y) hν hk hA hρ'),
    (hg.comp hfl).eventually (Pair.Width.local_width (W := W) (Y := Y) hν hk hA (by norm_num : (0:ℝ) < 1/16)),
    hp.length.eventually_ge_atTop 8,hfl.eventually (hp.length.eventually_ge_atTop 8)]
    with n c₁ c₂ hl c₃ c₄ c₅ c₆
  obtain ⟨hL,hs,hn⟩ := hl
  let m := ⌊ρ*(n:ℝ)⌋₊
  let L := ⌊ρ/16*(n:ℝ)⌋₊
  have hnpos : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (m:ℝ) ≤ ρ*n := Nat.floor_le (by positivity)
  have hLn : (L:ℝ) ≤ ρ/16*n := Nat.floor_le (by positivity)
  have hLm : (L:ℝ) ≤ m := Nat.cast_le.mpr (by omega)
  have hmL : (m:ℝ) ≤ 32*L := by
    have h := mul_le_mul_of_nonneg_left hn hρ.le
    have h' : ρ*(32/ρ*L) = 32*L := by field_simp
    exact hm.trans (h.trans_eq h')
  have hLpos : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have htot : total (finest W ν Y k A α κ m - finest W ν Y k A α κ n) L ≤ e' := by
    rcases le_total n m with h | h
    · refine c₁ m L h (hm.trans ?_) (hLn.trans ?_) (hmL.trans ?_)
      · exact mul_le_mul_of_nonneg_right (by unfold T; linarith) hnpos
      · exact mul_le_mul_of_nonneg_right (by unfold T; linarith) hnpos
      · exact mul_le_mul_of_nonneg_right (by unfold T; linarith) hLpos.le
    · rw [total_comm]
      have hnL : (n:ℝ) ≤ T*L := hn.trans (mul_le_mul_of_nonneg_right (by unfold T; linarith) hLpos.le)
      refine c₂ n L h (hnL.trans (mul_le_mul_of_nonneg_left hLm (by positivity))) (hLm.trans ?_) hnL
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hT
  have hin : Displacement.InBox ν L (divergence (finest W ν Y k A α κ m - finest W ν Y k A α κ n) j) := by
    rw [divergence_sub,finest,finest,reading_width,reading_width]
    refine ((c₄ m c₆ j).enlarge ?_).sub (c₃ n c₅ j)
    refine Nat.floor_le_floor ?_
    linarith
  have hprice := Pair.Width.price hJ hb hρ hL hs hn j hin
  have hpos : 0 ≤ (n:ℝ)^4 * Shell.mirror ν (divergence
      (finest W ν Y k A α κ m - finest W ν Y k A α κ n) j) m :=
    mul_nonneg (by positivity) (Shell.mirror_nonneg ..)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hpos]
  refine (hprice.trans (mul_le_mul_of_nonneg_left htot (by positivity))).trans_lt ?_
  have h₂ : J*(32/ρ)^4*e' = e/2 := by unfold e'; field_simp
  rw [h₂]
  exact half_lt_self he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
