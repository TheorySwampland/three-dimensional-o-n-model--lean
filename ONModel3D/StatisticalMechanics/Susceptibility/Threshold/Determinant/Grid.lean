module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Frame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Lattice
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The test at two macroscopic centres averages over a product of
translated lattice cubes. Its support is uniform in the mesh for a
fixed ratio of radii. Keep the labels of the two cubes distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid

open PhaseDiagram Direction Filter
open Decay.Tensor (point corner point_apply norm_le_of_apply)
open Decay.Chain (corner_add)
open scoped Topology

variable {k R L : ℕ} {x z : Point}

abbrev Cube (k : ℕ) := ↥(box k)
abbrev Label (k : ℕ) := Cube k ⊕ Cube k

def number (k : ℕ) : ℝ := (box k).card

theorem number_pos (k : ℕ) : 0 < number k := by
  rw [number, Pressure.box_card]
  positivity

def sample (R k : ℕ) (x z : Point) : Sample where
  J := Cube k × Cube k
  p := fun j => (x + point R j.1.val, z + point R j.2.val)
  w := fun _ => (number k)⁻¹ ^ 2
  nonneg := fun _ => sq_nonneg _
  mass := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
      Fintype.card_coe]
    change number k * number k * (number k)⁻¹ ^ 2 = 1
    have := number_pos k
    field_simp

def support (x z : Point) (R : ℕ) : Label k → Site :=
  Sum.elim (fun t => t.val + corner R x) (fun t => t.val + corner R z)

def pair : Cube k × Cube k → Label k × Label k :=
  fun j => (Sum.inl j.1, Sum.inr j.2)

theorem pair_injective : Function.Injective (pair (k := k)) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  simp only [pair, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
  exact Prod.ext h.1 h.2

def weight (k : ℕ) (a : ℝ) (_ : Label k) : ℝ := (number k)⁻¹ / a^2

theorem weight_nonneg (a : ℝ) (i : Label k) : 0 ≤ weight k a i :=
  div_nonneg (inv_nonneg.mpr (number_pos k).le) (sq_nonneg _)

theorem weight_bound (a : ℝ) (j : (sample R k x z).J) :
    |(sample R k x z).w j / a ^ 4| ≤ weight k a (pair j).1 * weight k a (pair j).2 := by
  change |(number k)⁻¹ ^ 2 / a ^ 4| ≤ ((number k)⁻¹ / a^2) * ((number k)⁻¹ / a^2)
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), ← sq, div_pow, ← pow_mul]

theorem charge_eq {F : Frame} (hr : 1 ≤ R) (hs : F.site = corner R)
    (j : (sample R k x z).J) :
    F.charge ((sample R k x z).p j).1 ((sample R k x z).p j).2 =
      XY.evaluation (support x z R (pair j).1) / XY.evaluation (support x z R (pair j).2) := by
  rcases j with ⟨i,j⟩
  simp only [Frame.charge, hs, sample, corner_add hr, pair, support, Sum.elim_inl, Sum.elim_inr]

theorem displacement (hR : 1 ≤ R) (hL : 1 ≤ L) (w : Cube (R/L)) :
    ‖point R w.val‖ ≤ 2 / (L:ℝ) := by
  have h : (R/L:ℕ) * L ≤ R := Nat.div_mul_le_self R L
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  rw [div_eq_mul_one_div]
  refine norm_le_of_apply (by positivity) fun i => ?_
  rw [point_apply, abs_div, Nat.abs_cast, div_le_div_iff₀ hR' hL', one_mul]
  have ha := (Pressure.box_mem_iff w.val _).mp w.property i
  have hb : |(w.val i : ℝ)| ≤ ((R/L:ℕ):ℝ) := by
    rw [abs_le]
    exact ⟨by simpa only [Int.cast_neg, Int.cast_natCast] using
      (Int.cast_le (R := ℝ)).mpr ha.1,
      by simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr ha.2⟩
  exact (mul_le_mul_of_nonneg_right hb hL'.le).trans (by exact_mod_cast h)

theorem distance (hR : 1 ≤ R) (hL : 1 ≤ L) (j : (sample R (R/L) x z).J) :
    dist ((sample R (R/L) x z).p j) (x,z) ≤ 2 / (L:ℝ) := by
  rcases j with ⟨u,v⟩
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  change max ‖x + point R u.val - x‖ ‖z + point R v.val - z‖ ≤ 2 / (L:ℝ)
  rw [add_sub_cancel_left, add_sub_cancel_left]
  exact max_le (displacement hR hL u) (displacement hR hL v)

theorem small {U : Set (Point × Point)} (hU : U ∈ 𝓝 (x,z)) :
    ∀ᶠ L : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → ∀ j, (sample R (R/L) x z).p j ∈ U := by
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2/ε)]
    with L hL h r hr j
  refine hs (Metric.mem_ball.mpr ((distance hr hL j).trans_lt ?_))
  exact (div_lt_iff₀' (Nat.cast_pos.mpr hL : (0 : ℝ) < L)).mpr ((div_lt_iff₀ hε).mp h)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid
end
