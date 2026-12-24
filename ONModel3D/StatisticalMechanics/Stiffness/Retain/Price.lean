module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Agent
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Telescope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The mean square of a function in a box in terms of its weighted energy and of the
price of the weights over the doubling boxes, and the decay of the means of a
function read at the representatives, road.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal Topology

variable {W : LatticeBond → ℝ} {v u : Site → ℝ} {E K : ℝ} {R s : ℕ} {D : Set Site} {z : Site}

/-- The factor of one doubling scale. -/
def scaleRate (j : ℕ) : ℝ := ((2:ℝ) ^ j) ^ (-(1/2) : ℝ)

theorem scaleRate_pos (j : ℕ) : 0 < scaleRate j := by unfold scaleRate; positivity

theorem scaleRate_eq (j : ℕ) : scaleRate j = ((2:ℝ) ^ (-(1/2) : ℝ)) ^ j := by
  rw [scaleRate, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul zero_le_two, mul_comm]

theorem summable_scaleRate : Summable scaleRate := by
  refine (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : (-(1/2) : ℝ) < 0))).congr
      fun j => (scaleRate_eq j).symm

/-- The price of the weights over all doubling boxes. -/
def price (W : LatticeBond → ℝ) (R : ℕ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (scaleRate j) * ENNReal.ofReal (1 + load W (2 ^ j * R))

theorem price_pos (hW : ∀ e, 1 ≤ W e) (R : ℕ) : 0 < price W R := by
  refine lt_of_lt_of_le ?_ (le_tsum (fun j => ENNReal.ofReal (scaleRate j) *
    ENNReal.ofReal (1 + load W (2 ^ j * R))) 0)
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (scaleRate_pos 0)).ne' (ENNReal.ofReal_pos.mpr ?_).ne'
  have := load_nonneg (fun e => one_pos.trans_le (hW e)) (2 ^ 0 * R)
  linarith only [this]

/-- The mean square of a function whose means vanish at infinity. -/
theorem box_square_le (hW : ∀ e, 1 ≤ W e) (hR : 0 < R)
    (hE : ∀ F : Finset LatticeBond, ∑ e ∈ F, (v (target e) - v e.1) ^ 2 / W e ≤ E)
    (hv : Tendsto (fun j : ℕ => mean (box (2 ^ j * R)) v) atTop (𝓝 0)) (hp : price W R ≠ ∞) :
    ∑ x ∈ box R, v x ^ 2 ≤ 29403 * (R:ℝ) ^ 2 * E * (price W R).toReal ^ 2 := by
  have hW' (e : LatticeBond) : 0 < W e := one_pos.trans_le (hW e)
  have hE' (F : Finset LatticeBond) : ∑ e ∈ F, Geometry.slope v e ^ 2 / W e ≤ E := by
    simpa only [Geometry.slope, sq_abs] using hE F
  have hE₀ : 0 ≤ E := by simpa using hE ∅
  have hL (j : ℕ) := load_nonneg hW' (2 ^ j * R)
  have hK (J : ℕ) : ∑ j ∈ Finset.range J, dyadic W R j ≤ (price W R).toReal := by
    have h1 (j : ℕ) : dyadic W R j ≤ scaleRate j * (1 + load W (2 ^ j * R)) := by
      refine mul_le_mul_of_nonneg_left ?_ (scaleRate_pos j).le
      rcases le_total (load W (2 ^ j * R)) 1 with h | h
      · exact (Real.rpow_le_one (hL j) h (by norm_num)).trans (by linarith only [hL j])
      · refine ((Real.rpow_le_rpow_of_exponent_le h (by norm_num)).trans_eq (Real.rpow_one _)).trans ?_
        linarith only []
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    refine (ENNReal.ofReal_le_iff_le_toReal hp).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (scaleRate_pos j).le
      (by linarith only [hL j])]
    simp only [ENNReal.ofReal_mul (scaleRate_pos _).le]
    exact sum_le_tsum _
  have h := telescope_doubling hW' hR hE' hv hK
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hc : (0:ℝ) < (box R).card := by exact_mod_cast (box_nonempty R).card_pos
  rw [mean, div_le_iff₀ hc] at h
  refine h.trans ?_
  have hc' : ((box R).card : ℝ) ≤ 27 * (R:ℝ) ^ 3 := by
    rw [Pressure.box_card]
    push_cast
    calc _ ≤ (3 * (R:ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hR']) 3
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left hc' (by positivity)).trans_eq ?_
  field_simp
  ring

private theorem third_le (j : ℕ) : (2 * 2 ^ (j/3) + 1) ^ 3 ≤ 27 * 2 ^ j := by
  have h1 : 1 ≤ 2 ^ (j/3) := Nat.one_le_two_pow
  calc _ ≤ (3 * 2 ^ (j/3)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 27 * 2 ^ (j/3*3) := by rw [mul_pow, ← pow_mul]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self j 3))

/-- If the representatives are near, then the means of a function which is square
summable on the retained set vanish at infinity. -/
theorem mean_agent (hD : Tame D) (hs : 0 < s)
    (hu : Summable fun x => if x ∈ retained D then u x ^ 2 else 0)
    (hd : ∀ᶠ j : ℕ in atTop, ∀ x ∈ move z (box (2 ^ j * s)),
      dist x (agent D x) < ((2 ^ (j/3) : ℕ) : ℝ)) :
    Tendsto (fun j : ℕ => mean (box (2 ^ j * s)) fun x => u (agent D (z + x))) atTop (𝓝 0) := by
  let g (x : Site) : ℝ := if x ∈ retained D then u x ^ 2 else 0
  have hg (x : Site) : 0 ≤ g x := by
    simp only [g]
    split
    · exact sq_nonneg _
    · exact le_rfl
  refine mean_tendsto (M := 27 * ∑' x, g x) hs ?_
  filter_upwards [hd] with j hj
  let S := box (2 ^ j * s)
  let φ (x : Site) := agent D (z + x)
  have hφ (x : Site) : u (φ x) ^ 2 = g (φ x) := (ite_eq_left (agent_mem hD _)).symm
  have hfib (y : Site) : ((S.filter fun x => φ x = y).card : ℝ) ≤ 27 * 2 ^ j := by
    have hsub : (S.filter fun x => φ x = y).map (addLeftEmbedding z) ⊆ move y (box (2 ^ (j/3))) := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨hx', rfl⟩ := Finset.mem_filter.mp hx
      exact Scalar.mem_cell_iff.mpr (hj _ ((mem_move z x).mpr hx')).le
    have h := Finset.card_le_card hsub
    rw [Finset.card_map, move, Finset.card_map, Pressure.box_card] at h
    exact_mod_cast h.trans (third_le j)
  have h2 : (0:ℝ) ≤ ∑' x, g x := tsum_nonneg hg
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  calc
    _ = ∑ x ∈ S, g (φ x) := Finset.sum_congr rfl fun x _ => hφ x
    _ = ∑ y ∈ S.image φ, ((S.filter fun x => φ x = y).card : ℝ) * g y := by
      rw [Finset.sum_comp]
      simp only [nsmul_eq_mul]
    _ ≤ ∑ y ∈ S.image φ, 27 * 2 ^ j * g y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hfib y) (hg y)
    _ = 27 * 2 ^ j * ∑ y ∈ S.image φ, g y := (Finset.mul_sum _ _ _).symm
    _ ≤ 27 * 2 ^ j * ∑' x, g x := mul_le_mul_of_nonneg_left (hu.sum_le_tsum _ fun x _ => hg x)
      (by positivity)
    _ ≤ 27 * 2 ^ j * (∑' x, g x) * s := le_mul_of_one_le_right (by positivity) hs'
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
