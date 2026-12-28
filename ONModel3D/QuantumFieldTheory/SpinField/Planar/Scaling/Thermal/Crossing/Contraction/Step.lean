module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction.Yukawa
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Annulus

/-! A compactness argument at consecutive dyadic radii. Keeping a
small multiple of the entire box density in the maximum prevents a
vanishing axial reading in the hypothetical saturating sequence.
The old axis bounds the cost of the newly added annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction

open Critical Filter NonGaussian Threshold
open Equator.Rigid (line factor calibration tendsto_axial)
open IntegerCharge.Growth.Price (shell_sum)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest}

private theorem scalar {d a b r p L : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hl : L ≤ p*d)
    (hh : r * max a (d/216) ≤ 2*b) :
    r * (p*a) ≤ 2*(p*b) ∧ r * (L/216) ≤ 2*(p*b) := by
  have hu : r * (p * max a (d/216)) ≤ 2*(p*b) := by
    rw [mul_left_comm r,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hh hp
  constructor
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left ..) hp) hr).trans hu
  refine (mul_le_mul_of_nonneg_left ?_ hr).trans hu
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ..) hp)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl (by norm_num)

theorem axis_step (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Excluded ν S f) :
    ∃ r : ℝ, r < 1 ∧ ∀ᶠ n : ℕ in atTop,
      2 * axial ν (2*n) ≤ r * max (axial ν n) (boxDensity ν n / 216) := by
  let r (i : ℕ) := 1 - 1/((i:ℝ)+1)
  have hr (i) : r i < 1 := sub_lt_self _ (by positivity)
  have hr₀ (i) : 0 ≤ r i :=
    sub_nonneg.mpr (div_le_self one_pos.le (by simp))
  have hr' : Tendsto r atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra h
  have hx (i : ℕ) : ∃ᶠ n : ℕ in atTop,
      r i * max (axial ν n) (boxDensity ν n / 216) < 2 * axial ν (2*n) := by
    by_contra! he
    exact h ⟨r i,hr i,he⟩
  choose v hv hh using fun i : ℕ => (hx i).forall_exists_of_atTop (i+1)
  have hpos (i) : 0 < v i := (Nat.succ_pos i).trans_le (hv i)
  have hg : Tendsto v atTop atTop := tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hv i))
    tendsto_id
  have ha : Vanishing (fun i => reciprocal (v i) (hpos i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hg)
  obtain ⟨k,Q,hk,hl,_⟩ := probe_extract hν hS hf ha
  let u := v ∘ k
  have hu (i) : 0 < u i := hpos _
  have hg' : Tendsto u atTop atTop := hg.comp hk.tendsto_atTop
  have hQ : Q ∈ clusterLaws ν S f := ⟨_,ha.subseq hk,hl.1⟩
  have h₁ := tendsto_axial hν hS hf hu hg' hl.1 (m := u) one_pos
    (tendsto_const_nhds.congr fun i => (div_self (Nat.cast_pos.mpr (hu i)).ne').symm)
  have h₂ := tendsto_axial hν hS hf hu hg' hl.1 (m := fun i => 2*u i) two_pos
    (tendsto_const_nhds.congr fun i => by
      rw [Nat.cast_mul,Nat.cast_two,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hu i)).ne'])
  obtain ⟨L,_,hL,_,hy⟩ := calibration hν hS hf
  have hc := (hy u hu hg').mono fun i hi => scalar
    (show 0 ≤ factor ν S f (u i) (hu i) from sq_nonneg _) (hr₀ (k i)) hi.1
    (hh (k i)).le
  have ht' := hr'.comp hk.tendsto_atTop
  have he := le_of_tendsto_of_tendsto (ht'.mul h₁) (h₂.const_mul 2) (hc.mono fun _ h => h.1)
  have hb := le_of_tendsto_of_tendsto (ht'.mul_const (L/216)) (h₂.const_mul 2)
    (hc.mono fun _ h => h.2)
  have hp := (Equator.Rigid.line_order hν hS hf hQ one_pos one_lt_two.le).2
  have hd := drop hν hS hf ht hQ (by linarith only [hp,hb,hL])
  linarith only [he,hd]

def budget (ν : Collision.State) (n : ℕ) : ℝ :=
  max ((n:ℝ)^3 * axial ν n) (boxSum ν n / 216)

theorem compares (hν : IsFreeBoundaryState betaChi ν) {n : ℕ} (hn : 1 ≤ n) :
    boxSum ν n / 216 ≤ budget ν n ∧
      budget ν n ≤ max pointDecayConstant 1 * boxSum ν n := by
  have h := (boxSum_pos hν n).le
  refine ⟨le_max_right ..,max_le ?_ ?_⟩
  · rw [mul_comm]
    exact ((le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 3)).mp (axial_upper hν hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) h)
  exact (div_le_self h (by norm_num : (1:ℝ) ≤ 216)).trans (le_mul_of_one_le_left h (le_max_right ..))

theorem step (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Excluded ν S f) :
    ∃ A : ℝ, 2 ≤ A ∧ A < 4 ∧ ∀ᶠ n : ℕ in atTop, budget ν (2*n) ≤ A * budget ν n := by
  obtain ⟨r,hr,hs⟩ := axis_step hν hS hf ht
  let A := max 2 (4*r)
  have hA : 2 ≤ A := le_max_left ..
  refine ⟨A,hA,max_lt (by norm_num) (by linarith only [hr]),?_⟩
  filter_upwards [hs,eventually_gt_atTop 0] with n h h₀
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h₀
  have he : (n:ℝ)^3 * max (axial ν n) (boxDensity ν n / 216) = budget ν n := by
    rw [mul_max_of_nonneg _ _ (pow_nonneg hn.le 3),boxDensity,← mul_div_assoc,
      mul_div_cancel₀ _ (pow_pos hn 3).ne']
    rfl
  have hp : 0 ≤ budget ν n := (div_nonneg (boxSum_pos hν n).le
    (by norm_num : (0:ℝ) ≤ 216)).trans (le_max_right ..)
  apply max_le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 2 (4*r)) hp)
    rw [← he,Nat.cast_mul,Nat.cast_two]
    exact (show ((2:ℝ)*n)^3 * axial ν (2*n) = 4 * (n:ℝ)^3 * (2*axial ν (2*n)) by ring).le.trans
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hA hp)
    have hb := shell_sum hν (R := 2*n) (m := n) (by omega) (by omega)
    rw [Nat.cast_mul,Nat.cast_two] at hb
    have h₁ : (n:ℝ)^3 * axial ν n ≤ budget ν n := le_max_left ..
    have h₂ : boxSum ν n / 216 ≤ budget ν n := le_max_right ..
    linarith only [hb,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction
end
