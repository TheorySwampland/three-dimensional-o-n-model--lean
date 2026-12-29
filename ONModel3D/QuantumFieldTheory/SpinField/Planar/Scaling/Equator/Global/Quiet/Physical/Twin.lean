module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Arc
public import UniqueCFT.Entropy.Curve.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two centered circular windows at physical orbit radius one.
Their common part and the two extensions give the lattice twin charge
after conversion from physical coordinates to lattice units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Real UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open UniqueCFT.Geometry (angleWidth)

def first (n k : ℕ) :=
  arc (π/2 - (k:ℝ)*Loop.arc n/2 - Loop.arc n) (π/2 + (k:ℝ)*Loop.arc n/2)

def last (n k : ℕ) :=
  arc (π/2 - (k:ℝ)*Loop.arc n/2) (π/2 + (k:ℝ)*Loop.arc n/2 + Loop.arc n)

variable {n k : ℕ} {κ r : ℝ}

private theorem halfspan (hn : 0 < n) (ht : k+2 ≤ 12*n) :
    Loop.arc n + (k:ℝ)*Loop.arc n/2 ≤ 3*π/4 := by
  linarith only [Quiet.total hn ht]

private theorem thickness_mul (hκ : 1 < κ) : (κ+1)*thickness κ = 1 := by
  have hp : 0 < κ+1 := add_pos (zero_lt_one.trans hκ) zero_lt_one
  rw [thickness, mul_one_div, div_self hp.ne']

theorem twin_shape (hn : 0 < n) (hk : 0 < k) (ht : k+2 ≤ 12*n) :
    ∃ d : ℝ, 0 < d ∧ ∀ {κ : ℝ}, κ ∈ Ioo (1:ℝ) 2 →
      Price.Shape (κ*thickness κ) (thickness κ) d False
        (first n k κ \ last n k κ) (first n k κ ∩ last n k κ) (last n k κ \ first n k κ) := by
  let h := Loop.arc n
  let u := (k:ℝ)*h/2
  have hh : 0 < h := Loop.Lattice.angle_pos hn
  have hu : 0 < u := div_pos (mul_pos (Nat.cast_pos.mpr hk) hh) two_pos
  have hku : h ≤ 2*u := by
    have hb := le_mul_of_one_le_left hh.le (Nat.one_le_cast.mpr hk)
    dsimp only [u]
    linarith only [hb]
  have hspan : h+u ≤ 3*π/4 := halfspan hn ht
  have hhπ : h < π := by
    have hb := le_mul_of_one_le_left hh.le (Nat.one_le_cast.mpr hn)
    change h ≤ (n:ℝ)*Loop.arc n at hb
    rw [Loop.Lattice.width hn, angleWidth] at hb
    linarith only [hb, pi_pos]
  have hsin := sin_pos_of_pos_of_lt_pi hh hhπ
  have hv : 0 < min u (π/4) := lt_min hu (by positivity)
  have hv' : min u (π/4) < π := (min_le_right ..).trans_lt (by linarith only [pi_pos])
  let δ := min (1/8:ℝ) (min (sin h/32) (sin (min u (π/4))))
  have hδ : δ ∈ Ioc (0:ℝ) (1/8) :=
    ⟨lt_min (by norm_num) (lt_min (by positivity) (sin_pos_of_pos_of_lt_pi hv hv')), min_le_left ..⟩
  have hcut : δ ≤ sin (min u (π/4)) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,hδ.1,?_⟩
  intro κ hκ
  let r := thickness κ
  let R := κ*r
  have hr : 0 < r := one_div_pos.mpr (add_pos (zero_lt_one.trans hκ.1) zero_lt_one)
  have hR : r ≤ R := le_mul_of_one_le_left hr.le hκ.1.le
  have houter : R ≤ 2*r := mul_le_mul_of_nonneg_right hκ.2.le hr.le
  have hg : Gap (R+r) r := ⟨hr,by linarith only [hR,hr]⟩
  have hclear : δ*r ≤ r/32*sin h := by
    have hb : δ ≤ sin h/32 := (min_le_right ..).trans (min_le_left ..)
    exact (mul_le_mul_of_nonneg_right hb hr.le).trans_eq (by ring)
  have g : Price.Shape R r δ False (Price.Arc.first (R+r) r h u) (Price.Arc.base (R+r) r h u)
      (Price.Arc.last (R+r) r h u) := by
    refine ⟨hr,hR,houter,hδ,Price.Arc.first_window ..,Price.Arc.base_window ..,
      Price.Arc.last_window ..,?_,?_,?_,?_,?_,?_⟩
    · exact disjoint_left.mpr fun _ ha hb => ha.2 hb.2
    · exact disjoint_left.mpr fun _ hz hb => hz.2 hb.1
    · intro z hz
      have hz' : z ∈ Price.Arc.firstPatch (R+r) r h u := hz.elim (fun h => h.1) (fun h => h.1)
      have hl := (Price.Arc.radial_bounds hg.large hz').2
      linarith only [hl,houter]
    · exact fun _ hz => hclear.trans (Price.Arc.first_clearance hg hh hku hspan hz)
    · exact fun _ hz => (Price.Arc.last_clearance hg hh hku hspan hz).trans (neg_le_neg hclear)
    · intro z hz
      simpa only [or_false] using Price.Arc.section_mem hr hR hh.le hu hspan hδ hcut hz
  have hsum : R+r = 1 := calc
    R+r = (κ+1)*r := by dsimp only [R]; ring
    _ = 1 := thickness_mul hκ.1
  rw [hsum] at g
  exact g

theorem twin_eq (S : Finset Sweep.Site → ℝ) (hn : 0 < n) (hk : 0 < k) (ht : k+2 ≤ 12*n)
    (hκ : κ ∈ Ioo (1:ℝ) 2) (hr : 0 < r) :
    Quiet.twin S (κ*r+r) r n k =
      Curve.reading S ((κ+1)*r) (first n k κ ∩ last n k κ)
        (first n k κ \ last n k κ) (last n k κ \ first n k κ) := by
  let h := Loop.arc n
  let u := (k:ℝ)*h/2
  let N := (κ+1)*r
  have hN : 0 < N := mul_pos (add_pos (zero_lt_one.trans hκ.1) zero_lt_one) hr
  have hN₀ : N = κ*r+r := by dsimp only [N]; ring
  have hN₁ : N*thickness κ = r := calc
    N*thickness κ = (κ+1)*thickness κ*r := by dsimp only [N]; ring
    _ = r := by rw [thickness_mul hκ.1, one_mul]
  have h₁ : magnify N (first n k κ) = Price.Arc.firstPatch (κ*r+r) r h u := by
    rw [first, arc, arc_scale hN, mul_one, hN₁, hN₀]
    rfl
  have h₂ : magnify N (last n k κ) = Price.Arc.lastPatch (κ*r+r) r h u := by
    rw [last, arc, arc_scale hN, mul_one, hN₁, hN₀]
    rfl
  have hi := smul_right_injective ℂ hN.ne'
  have hm (U V : Set ℂ) : magnify N (U \ V) = magnify N U \ magnify N V := image_sdiff hi U V
  have hmeet (U V : Set ℂ) : magnify N (U ∩ V) = magnify N U ∩ magnify N V := image_inter hi
  have hR : r ≤ κ*r := le_mul_of_one_le_left hr.le hκ.1.le
  have hg : Gap (κ*r+r) r := ⟨hr,by linarith only [hr,hR]⟩
  have hh : 0 < h := Loop.Lattice.angle_pos hn
  have hu : 0 ≤ u := (div_pos (mul_pos (Nat.cast_pos.mpr hk) hh) two_pos).le
  have hc := Price.Arc.charge_eq S hg hh.le hu (halfspan hn ht)
  rw [show 2*u = (k:ℝ)*h by dsimp only [u]; ring] at hc
  have hw₁ : Sweep.Window (first n k κ) := (arc_nested ..).window hκ
  have hw₂ : Sweep.Window (last n k κ) := (arc_nested ..).window hκ
  rw [← (Curve.sample_eq S hN (hw₁.inter hw₂) (hw₁.sdiff hw₂) (hw₂.sdiff hw₁)).2]
  simp only [Curve.sample, hm, hmeet, h₁, h₂]
  exact hc.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
