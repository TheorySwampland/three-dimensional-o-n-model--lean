module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Calibration
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Ratio
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Condition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Local
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Normalize a finite nonnegative reading by its total weight. A uniform
lower bound on the magnetic kernel over the reference region bounds the
weight by the uncentered mean. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction

open Filter PhaseDiagram Synchronous Determinant Direction
open QuantumFieldTheory.SpinField
open NonGaussian.Threshold (axial_pos axial_upper free_boundary beta_pos)
open Critical (pointDecayConstant_pos mem_box_norm)

variable {β c C : ℝ} {K : Set (Point × Point)}

theorem normalize {ι : Type} {G : Frame} {V : Reading} (T : Finset ι)
    (p : ι → Point × Point) (w : ι → ℝ) (hc : 0 < c) (hm : ∀ q ∈ K, c ≤ G.m β q.1 q.2)
    (hk : ∀ j ∈ T, p j ∈ K) (hw : ∀ j ∈ T, 0 ≤ w j)
    (hv : V = ∑ j ∈ T, w j • G.W (p j).1 (p j).2)
    (hH : 0 < G.H) (he : G.H = cov (XY.freeState β) V G.Y)
    (hC : E (XY.freeState β) V ≤ C) :
    ∃ (S : Sample) (d : ℝ), (∀ j, S.p j ∈ K) ∧ |d| ≤ C / c ∧
      G.H = cov (XY.freeState β) (Direction.reference G S d 0) G.Y := by
  let d := ∑ j ∈ T, w j
  have hd : 0 < d := by
    refine (Finset.sum_nonneg hw).lt_of_ne fun hz => ?_
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hz.symm
    have hv' : V = 0 := hv.trans (Finset.sum_eq_zero fun j hj => by rw [hzero j hj,zero_smul])
    rw [hv',cov,zero_mul,map_zero,zero_mul,sub_zero] at he
    exact hH.ne' he
  let S : Sample := {
    J := ↥T
    p := fun j => p j
    w := fun j => w j / d
    nonneg := fun j => div_nonneg (hw j j.2) hd.le
    mass := by rw [← Finset.sum_div,Finset.sum_coe_sort T w]; exact div_self hd.ne' }
  refine ⟨S,d,fun j => hk j j.2,?_,?_⟩
  · rw [abs_of_pos hd,le_div_iff₀ hc]
    rw [hv,map_sum] at hC
    unfold d
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun j hj =>
      (mul_le_mul_of_nonneg_left (hm _ (hk j hj)) (hw j hj)).trans_eq
        (by rw [map_smul,smul_eq_mul]; rfl)).trans hC
  · suffices Direction.reference G S d 0 = V by rwa [this]
    rw [Direction.reference,zero_smul,sub_zero,Finset.smul_sum,hv,
      ← Finset.sum_coe_sort T (fun j => w j • G.W (p j).1 (p j).2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change d • ((w j / d) • G.W (p j).1 (p j).2) = _
    rw [smul_smul,mul_div_cancel₀ _ hd.ne']

theorem region_lower [NonGaussian.IsBoundaryPhase β] {F : ℕ → Frame} {R : ℕ → ℕ}
    (hK : IsCompact K) (hd : Small.Density β) (hs : Scale β F R) :
    ∃ c > (0:ℝ), ∀ᶠ i in atTop, ∀ q ∈ K, c ≤ (F i).m β q.1 q.2 := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := fun q => q.2 - q.1)
    (continuous_snd.sub continuous_fst).continuousOn
  obtain ⟨T,hT⟩ := exists_nat_gt (M+4)
  obtain ⟨c,hc,hl⟩ := hd T
  have hp := pointDecayConstant_pos
  have hν := free_boundary (β := β)
  refine ⟨_,div_pos hc hp,?_⟩
  filter_upwards [hs.grow.eventually_ge_atTop 1,hs.sites,hs.unit] with i hi he hu q hq
  rw [Small.magnetic beta_pos.le,hu,he,le_inv_mul_iff₀ (axial_pos hν _)]
  have hbox : Decay.Tensor.corner (R i) q.2 - Decay.Tensor.corner (R i) q.1 ∈ box (T*R i) := by
    rw [mem_box_norm,Nat.cast_mul]
    apply Decay.Chain.site_norm hi
    rw [Decay.Tensor.point_sub]
    have hx := Decay.Tensor.norm_corner_le hi q.1
    have hz := Decay.Tensor.norm_corner_le hi q.2
    have ht : (2:ℝ) / R i ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hi)
    refine (norm_sub_le_norm_sub_add_norm_sub _ q.2 _).trans ?_
    have hx' := norm_sub_le_norm_sub_add_norm_sub q.2 q.1
      (Decay.Tensor.point (R i) (Decay.Tensor.corner (R i) q.1))
    rw [norm_sub_rev q.1] at hx'
    linarith only [hx,hz,ht,hx',hM q hq,hT]
  refine le_trans (mul_le_mul_of_nonneg_right (axial_upper hν hi)
    (div_pos hc hp).le) (le_trans ?_ (hl _ hi _ hbox))
  rw [NonGaussian.Threshold.boxDensity,mul_div_assoc]
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction
