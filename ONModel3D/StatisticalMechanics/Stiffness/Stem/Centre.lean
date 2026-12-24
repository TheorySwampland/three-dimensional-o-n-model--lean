module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Mesh
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Transfer
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Statement
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Data.Finset.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A centre which is not good has a weighted sum of the costs of the amplitudes
above the threshold, unless the means at the ends of the paths are deep. There
are finitely many weights for each centre, independent of the scale,
continuity/span.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open PhaseDiagram
open Color (amplitude magnet height)
open Mark (Axes)
open scoped Classical

variable {N : ℕ+} {β : ℝ} {E : Axes N} {σ : SpinConfiguration N}

/-- The costs of both means drop along each step up to the costs of both amplitudes. -/
theorem drops_depth (hβ : 0 < β) (hp : IsInner (amplitude E.p σ) ∧ ∀ x, 0 < magnet β 0 (amplitude E.p σ) x)
    (hq : IsInner (amplitude E.q σ) ∧ ∀ x, 0 < magnet β 0 (amplitude E.q σ) x) :
    Drops (fun x => depth β (amplitude E.p σ) x + depth β (amplitude E.q σ) x)
      (fun x => 2 * (toll (amplitude E.p σ) x + toll (amplitude E.q σ) x)) (2 * bondCost β) := by
  refine ⟨mul_nonneg zero_le_two (bondCost_nonneg hβ), fun x => mul_nonneg zero_le_two
    (add_nonneg (toll_nonneg hp.1 x) (toll_nonneg hq.1 x)), fun x y hy => ?_⟩
  have h1 := depth_step hβ hp.1 (hp.2 x) hy
  have h2 := depth_step hβ hq.1 (hq.2 x) hy
  linarith only [h1, h2]

/-- The weights of a centre. The first choice is the box of radius K, the others are the
spreading paths from a site near the centre. -/
def centreWeight (ζ : ℝ) (c : Site) (K q n : ℕ) : Option Site → Site → ℝ
  | none => fun y => if y ∈ move c (box K) then 1 else 0
  | some v => fun y => 8 / ζ * meshWeight (c + v) q n y

theorem centreWeight_mem {ζ : ℝ} (hζ : 0 < ζ) {K q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (h : ((q:ℝ) ^ 2)⁻¹ + 2 / n ≤ ζ / 8) (c : Site) (o : Option Site) (y : Site) :
    centreWeight ζ c K q n o y ∈ Set.Icc (0:ℝ) 1 := by
  rcases o with _ | v
  · simp only [centreWeight]
    split <;> simp
  · refine ⟨mul_nonneg (by positivity) (meshWeight_nonneg _ _ _ _), ?_⟩
    refine (mul_le_mul_of_nonneg_left ((meshWeight_le hq hn (c + v) y).trans h)
      (by positivity)).trans_eq ?_
    field_simp

theorem move_near_subset {c v : Site} {H m ρ : ℕ} (hv : v ∈ box H) (h : m + H ≤ ρ) :
    move (c + v) (box m) ⊆ move c (box ρ) := by
  intro y hy
  rw [Geometry.mem_move_box] at hy ⊢
  rw [Pressure.box_mem_iff] at hv
  intro k
  have h1 := hv k
  have h2 := abs_le.mp (hy k)
  rw [Pi.add_apply] at h2
  rw [abs_le]
  omega

theorem sum_centreWeight {ζ : ℝ} {K H q n ρ : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (hK : K ≤ ρ)
    (hρ : 2 * n + q + H ≤ ρ) (c : Site) {o : Option Site} (ho : o ∈ Finset.insertNone (box H)) :
    ∑ y ∈ move c (box ρ), centreWeight ζ c K q n o y ≤ max ((box K).card : ℝ) (32 * n / ζ) := by
  rcases o with _ | v
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    simp only [centreWeight]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr, Finset.sum_const, nsmul_eq_mul, mul_one, move,
      Finset.card_map]
    have h := move_near_subset (c := c) (v := 0) (H := 0) (m := K) (ρ := ρ)
      ((Pressure.box_mem_iff ..).mpr fun i => by simp) (by omega)
    rwa [add_zero] at h
  · have hv : v ∈ box H := Finset.some_mem_insertNone.mp ho
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp only [centreWeight]
    rw [← Finset.mul_sum, sum_meshWeight hq hn (move_near_subset hv hρ)]
    ring

/-- A bad centre with shallow ends has a large weighted cost. -/
theorem centre_cases (hβ : 0 < β) (hp : IsInner (amplitude E.p σ) ∧ ∀ x, 0 < magnet β 0 (amplitude E.p σ) x)
    (hq : IsInner (amplitude E.q σ) ∧ ∀ x, 0 < magnet β 0 (amplitude E.q σ) x) {s ζ : ℝ} (hs : 0 < s)
    (hζ : 0 < ζ) {q n H K ρ : ℕ} (hq1 : 1 ≤ q) (hn : 1 ≤ n) (hK : K ≤ ρ) (hρ : 2 * n + q + H ≤ ρ)
    (hbond : (2 * q + 4 * n) * (2 * bondCost β) ≤ ζ / 4 * s) (c : Site)
    (hends : ∀ v ∈ box H, ∀ j ∈ Finset.range q ×ˢ Finset.range q,
      ∑ x ∈ fanCube (lane (c + v) j) 0 1 n, depth β (amplitude E.p σ) x ≤ ζ / 8 * s * (n:ℝ) ^ 3 ∧
        ∑ x ∈ fanCube (lane (c + v) j) 0 1 n, depth β (amplitude E.q σ) x ≤ ζ / 8 * s * (n:ℝ) ^ 3)
    (hbad : ¬ Good β E ζ q H K s c σ) : ∃ o ∈ Finset.insertNone (box H),
      77 / 20 ≤ ∑ y ∈ move c (box ρ), centreWeight ζ c K q n o y * expense E s σ y := by
  by_cases h1 : ∑ x ∈ move c (box K), expense E s σ x ≤ 77 / 20
  · have h2 : ∃ u ∈ move c (box H), ∑ x ∈ move u (box q), expense E s σ x + ζ < need β E s σ u := by
      by_contra hcon
      push Not at hcon
      exact hbad ⟨h1, hcon⟩
    obtain ⟨u, hu, hneed⟩ := h2
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    change ∑ x ∈ move (c + v) (box q), expense E s σ x + ζ < need β E s σ (c + v) at hneed
    refine ⟨some v, Finset.some_mem_insertNone.mpr hv, ?_⟩
    have h3 := (drops_depth hβ hp hq).mesh hq1 hn (c + v) (move_near_subset (c := c) hv hρ)
      (M := ζ / 4 * s) fun j hj => by
        have h4 := hends v hv j hj
        rw [Finset.sum_add_distrib]
        linarith only [h4.1, h4.2]
    have he (y : Site) : 2 * (toll (amplitude E.p σ) y + toll (amplitude E.q σ) y) =
        s * expense E s σ y := by
      rw [expense]
      field_simp
    have h5 : depth β (amplitude E.p σ) (c + v) + depth β (amplitude E.q σ) (c + v) =
        s * need β E s σ (c + v) := by
      rw [need]
      field_simp
    simp only [he, h5, mul_left_comm _ s, ← Finset.mul_sum] at h3
    have h6 := mul_lt_mul_of_pos_left hneed hs
    have h7 : s * (ζ / 2) < s * ∑ y ∈ move c (box ρ), meshWeight (c + v) q n y * expense E s σ y := by
      linarith only [h3, h6, hbond]
    have h8 := lt_of_mul_lt_mul_left h7 hs.le
    simp only [centreWeight, mul_assoc, ← Finset.mul_sum]
    have h9 := mul_lt_mul_of_pos_left h8 (show 0 < 8 / ζ by positivity)
    have h10 : 8 / ζ * (ζ / 2) = 4 := by field_simp; norm_num
    rw [h10] at h9
    linarith only [h9]
  · refine ⟨none, Finset.none_mem_insertNone, ?_⟩
    simp only [centreWeight, ite_mul, one_mul, zero_mul]
    have h2 := move_near_subset (c := c) (v := 0) (H := 0) (m := K) (ρ := ρ) ((Pressure.box_mem_iff ..).mpr fun i => by simp) (by omega)
    rw [add_zero] at h2
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h2]
    exact (not_le.mp h1).le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
