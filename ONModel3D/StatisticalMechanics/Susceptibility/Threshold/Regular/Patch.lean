module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Fixed separated neighborhoods in physical coordinates. The box
multiplier and the wall separation are chosen before taking the mesh
limit and work for all lattice points of the neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular

open Direction Filter
open PhaseDiagram.Decay.Tensor (point)
open PhaseDiagram.Decay.Chain (site_norm norm_point_sub)
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

def PairPatch (R : ℕ → ℕ) (M : ℕ → PairTable) (x z : Point) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ u v,
    dist (point (R i) u) x ≤ r → dist (point (R i) v) z ≤ r →
      PairBound (R i) C (M i) u v

def TriplePatch (R : ℕ → ℕ) (G : ℕ → TripleTable) (y x z : Point) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ t u v,
    dist (point (R i) t) y ≤ r → dist (point (R i) u) x ≤ r →
      dist (point (R i) v) z ≤ r → TripleBound (R i) C (G i) t u v

variable {x y z : Point} {u v : Site} {r : ℝ} {B n J : ℕ}

private theorem inside (hn : 1 ≤ n) (hx : ‖x‖ + r ≤ B)
    (hu : dist (point n u) x ≤ r) : u ∈ box (B*n) := by
  rw [mem_box_norm,Nat.cast_mul]
  apply site_norm hn
  rw [dist_eq_norm] at hu
  linarith only [hx,hu,norm_le_norm_sub_add (point n u) x]

private theorem apart (hn : 1 ≤ n) (hJ : 1 ≤ J) (hJ' : 16/(J:ℝ) < r)
    (hxz : 3*r ≤ dist x z) (hu : dist (point n u) x ≤ r) (hv : dist (point n v) z ≤ r) :
    ((8 * (n/J) : ℕ) : ℝ) < ‖u-v‖ := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hj : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have hd : ((n/J:ℕ):ℝ) ≤ (n:ℝ) / J := by
    rw [le_div_iff₀ hj]
    exact_mod_cast Nat.div_mul_le_self n J
  have hg : r ≤ dist (point n u) (point n v) := by
    rw [dist_comm] at hu
    linarith only [hu,hv,hxz,dist_triangle4 x (point n u) (point n v) z]
  have ht := norm_point_sub hn u v
  rw [← dist_eq_norm,dist_eq_norm u v] at ht
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have h₁ := mul_lt_mul_of_pos_right hJ' hn'
  rw [div_mul_eq_mul_div, mul_div_assoc] at h₁
  linarith only [h₁,hd,ht,mul_le_mul_of_nonneg_right hg hn'.le]

variable {R : ℕ → ℕ} {M L : ℕ → PairTable} {G H : ℕ → TripleTable}

private theorem choose_sizes (hr : 0 < r) (x y z : Point) :
    ∃ B J : ℕ, 1 ≤ B ∧ 1 ≤ J ∧ ‖x‖ + r ≤ B ∧ ‖y‖ + r ≤ B ∧ ‖z‖ + r ≤ B ∧
      16/(J:ℝ) < r := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (max (‖x‖+r) (max (‖y‖+r) (‖z‖+r))))
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 (16/r))
  have hb : 1 ≤ B := by exact_mod_cast (le_max_left ..).trans hB.le
  have hj : 1 ≤ J := by exact_mod_cast (le_max_left ..).trans hJ.le
  have h := (le_max_right ..).trans hB.le
  have ha := (le_max_right ..).trans h
  refine ⟨B,J,hb,hj,(le_max_left ..).trans h,(le_max_left ..).trans ha,
    (le_max_right ..).trans ha,?_⟩
  rw [div_lt_iff₀' (Nat.cast_pos.mpr hj : (0:ℝ) < J)]
  exact (div_lt_iff₀ hr).mp ((le_max_right ..).trans_lt hJ)

theorem Bound.pair (h : Bound R M L G H) (hr : Tendsto R atTop atTop) (hxz : x ≠ z) :
    PairPatch R M x z ∧ PairPatch R L x z := by
  let r := dist x z / 3
  have hp : 0 < r := div_pos (dist_pos.mpr hxz) (by norm_num)
  have hd : 3*r ≤ dist x z := by unfold r; linarith
  obtain ⟨B,J,hB,hJ,hx,_,hz,hJ'⟩ := choose_sizes hp x x z
  obtain ⟨C,hC,he⟩ := h B J hB hJ
  have hc : ∀ᶠ i in atTop, ∀ u v, dist (point (R i) u) x ≤ r →
      dist (point (R i) v) z ≤ r → PairBound (R i) C (M i) u v ∧
        PairBound (R i) C (L i) u v := by
    filter_upwards [hr.eventually_ge_atTop 1,he] with i hi hb u v hu hv
    have ha := hb u (inside hi hx hu) v (inside hi hz hv) (apart hi hJ hJ' hd hu hv)
    exact ⟨ha.1,ha.2.1⟩
  exact ⟨⟨r,C,hp,hC,hc.mono fun _ hi u v hu hv => (hi u v hu hv).1⟩,
    r,C,hp,hC,hc.mono fun _ hi u v hu hv => (hi u v hu hv).2⟩

theorem Bound.triple (h : Bound R M L G H) (hr : Tendsto R atTop atTop)
    (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z) :
    TriplePatch R G y x z ∧ TriplePatch R H y x z := by
  let r := min (dist x z) (min (dist y x) (dist y z)) / 3
  have hp : 0 < r := div_pos (lt_min (dist_pos.mpr hxz)
    (lt_min (dist_pos.mpr hyx) (dist_pos.mpr hyz))) (by norm_num)
  have hd : 3*r ≤ min (dist x z) (min (dist y x) (dist y z)) := by unfold r; linarith
  have hd' := hd.trans (min_le_right ..)
  obtain ⟨B,J,hB,hJ,hx,hy,hz,hJ'⟩ := choose_sizes hp x y z
  obtain ⟨C,hC,he⟩ := h B J hB hJ
  have hc : ∀ᶠ i in atTop, ∀ t u v, dist (point (R i) t) y ≤ r →
      dist (point (R i) u) x ≤ r → dist (point (R i) v) z ≤ r →
        TripleBound (R i) C (G i) t u v ∧ TripleBound (R i) C (H i) t u v := by
    filter_upwards [hr.eventually_ge_atTop 1,he] with i hi hb t u v ht hu hv
    exact (hb u (inside hi hx hu) v (inside hi hz hv)
      (apart hi hJ hJ' (hd.trans (min_le_left ..)) hu hv)).2.2 t (inside hi hy ht)
        (apart hi hJ hJ' (hd'.trans (min_le_left ..)) ht hu)
        (apart hi hJ hJ' (hd'.trans (min_le_right ..)) ht hv)
  exact ⟨⟨r,C,hp,hC,hc.mono fun _ hi t u v ht hu hv => (hi t u v ht hu hv).1⟩,
    r,C,hp,hC,hc.mono fun _ hi t u v ht hu hv => (hi t u v ht hu hv).2⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular
end
