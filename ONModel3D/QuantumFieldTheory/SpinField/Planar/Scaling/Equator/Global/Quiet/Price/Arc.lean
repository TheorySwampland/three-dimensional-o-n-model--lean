module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Arc.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Arc.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single positive slit width works for the centered twin arc at
all radii with ratio between one and two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Arc

open Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open UniqueCFT.Geometry (angleWidth)

variable {n k : ℕ}

/-- The centered twin charge has a slit in the upper half of the annulus. -/
theorem shape (S : Finset Sweep.Site → ℝ) (hn : 0 < n) (hk : 0 < k) (ht : k+2 ≤ 12*n) :
    ∃ δ ∈ Ioc (0:ℝ) (1/8), ∀ {R r : ℝ}, 0 < r → R ∈ Icc r (2*r) →
      ∃ A B T, Shape R r δ False A B T ∧
        Quiet.twin S (R+r) r n k = Arm.Slot.charge S A B T := by
  let h := Loop.arc n
  let u := (k:ℝ)*h/2
  have hh : 0 < h := Loop.Lattice.angle_pos hn
  have hu : 0 < u := div_pos (mul_pos (Nat.cast_pos.mpr hk) hh) two_pos
  have hku : h ≤ 2*u := by
    have hb := le_mul_of_one_le_left hh.le (Nat.one_le_cast.mpr hk)
    dsimp only [u]
    linarith only [hb]
  have hspan : h+u ≤ 3*π/4 := by
    have hb := Quiet.total hn ht
    change h + (k:ℝ)*h + h ≤ π+π/2 at hb
    dsimp only [u]
    linarith only [hb]
  have hhπ : h < π := by
    have hb := le_mul_of_one_le_left hh.le (Nat.one_le_cast.mpr hn)
    change h ≤ (n:ℝ)*Loop.arc n at hb
    rw [Loop.Lattice.width hn,angleWidth] at hb
    linarith only [hb,pi_pos]
  have hsin := sin_pos_of_pos_of_lt_pi hh hhπ
  have hv : 0 < min u (π/4) := lt_min hu (by positivity)
  have hv' : min u (π/4) < π := (min_le_right ..).trans_lt (by linarith only [pi_pos])
  let δ := min (1/8:ℝ) (min (sin h/32) (sin (min u (π/4))))
  have hδ : δ ∈ Ioc (0:ℝ) (1/8) :=
    ⟨lt_min (by norm_num) (lt_min (by positivity) (sin_pos_of_pos_of_lt_pi hv hv')),min_le_left ..⟩
  have hcut : δ ≤ sin (min u (π/4)) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,hδ,?_⟩
  intro R r hr hR
  let d := R+r
  have hg : Gap d r := ⟨hr,by dsimp [d]; linarith only [hr,hR.1]⟩
  have hclear : δ*r ≤ r/32*sin h := by
    have hb : δ ≤ sin h/32 := (min_le_right ..).trans (min_le_left ..)
    exact (mul_le_mul_of_nonneg_right hb hr.le).trans_eq (by ring)
  refine ⟨first d r h u,base d r h u,last d r h u,?_,?_⟩
  · refine ⟨hr,hR.1,hR.2,hδ,first_window ..,base_window ..,last_window ..,?_,?_,?_,?_,?_,?_⟩
    · exact disjoint_left.mpr fun _ ha hb => ha.2 hb.2
    · exact disjoint_left.mpr fun _ hz hb => hz.2 hb.1
    · intro z hz
      have hz' : z ∈ firstPatch d r h u := hz.elim (fun h => h.1) (fun h => h.1)
      have hl := (radial_bounds hg.large (show z ∈ region d r (π/2-u-h) (π/2+u) from hz')).2
      dsimp only [d] at hl
      linarith only [hl,hR.2]
    · exact fun _ hz => hclear.trans (first_clearance hg hh hku hspan hz)
    · exact fun _ hz => (last_clearance hg hh hku hspan hz).trans (neg_le_neg hclear)
    · intro z hz
      simpa only [or_false] using section_mem hr hR.1 hh.le hu hspan hδ hcut hz
  rw [Arc.charge_eq S hg hh.le hu.le hspan,show 2*u = (k:ℝ)*h by dsimp [u]; ring]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Arc
end
