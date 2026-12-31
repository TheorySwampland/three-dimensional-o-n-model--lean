module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Seam.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Front faces agree exactly. In the reflected hemisphere the
faces are constant-profile faces off the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam

open Critical.Interaction (radius)
open Real Set Filter
open Radial (factor z u w den)
open Split (face smoothPart)
open Collar (shape)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {d c κ s t y r r' K : ℝ} {f : ℝ → ℝ}

theorem face_front (hs : 0 < s) (hr : 0 ≤ r) (d c : ℝ) :
    face d (bridge d c s) r = face d (cap d c) r := by
  by_cases h : r < 2
  · have hz := z_pos ⟨hr,h.le⟩
    have he : bridge d c s =ᶠ[𝓝 (z r)] cap d c := by
      filter_upwards [lt_mem_nhds ((neg_neg_of_pos hs).trans_le hz)] with x hx
      exact bridge_cap hs hx.le d c
    rw [face,face,ite_eq_left h,ite_eq_left h,smoothPart,smoothPart,he.deriv_eq,he.eq_of_nhds]
  rw [face,face,ite_eq_right h,ite_eq_right h]

theorem Uniform.front (h : Uniform d κ K) (hc : |c| ≤ κ) (hs : 0 < s) (hs' : s ≤ 1) :
    Modulus K s (face d (bridge d c s)) := by
  have he := h.cap hc hs hs'
  constructor
  · intro r hr
    rw [face_front hs hr]
    exact he.size _ hr
  intro a ha b hb
  rw [face_front hs ha,face_front hs hb]
  exact he.diff _ ha _ hb

theorem constant (d : ℝ) (hr : 0 ≤ r) :
    smoothPart d (cap d 0) r = z r * chart d (r,0,0) := by
  simpa only [neg_zero,zero_mul] using cap_eq (abs_zero.trans_lt zero_lt_one) hr d

theorem face_far (hc : |c| < 1) (hs : 0 < s) (hr : 0 ≤ r) (hz : 3*s ≤ z r) (d : ℝ) :
    face d (shape d c s) r = face d (cap d 0) r := by
  by_cases h : r < 2
  · have hh : 3 ≤ min 3 (z r/s) := le_min le_rfl ((le_div_iff₀ hs).mpr hz)
    rw [face,face,ite_eq_left h,ite_eq_left h,constant d hr,shape_eq hc hr,chart_far hh]
  rw [face,face,ite_eq_right h,ite_eq_right h]

theorem Uniform.strip (h : Uniform d κ K) (hc : |c| ≤ κ) (hs : 0 < s)
    (hr : r ∈ Ico (0:ℝ) 2) (hz : z r ≤ 3*s) :
    let F := fun c => face d (shape d c s) r
    let G := face d (Near.cap d 0) r
    |G| ≤ 3*K*s ∧ |F c-G| ≤ 9*K*s^2 ∧
      |F c+F (-c)-2*G| ≤ 54*K*s^3 := by
  intro F G
  have hr' : r ∈ Icc (0:ℝ) 2 := ⟨hr.1,hr.2.le⟩
  have hy : min 3 (z r/s) ∈ Icc (0:ℝ) 3 :=
    ⟨le_min (by norm_num) (div_nonneg (z_pos hr') hs.le),min_le_left _ _⟩
  have he := h.changes hr' hc hy ((abs_of_nonneg (z_pos hr')).trans_le hz)
  have hc' := (abs_neg c).trans_lt (hc.trans_lt h.angle)
  simp only [F,G,face,ite_eq_left hr.2,shape_eq (hc.trans_lt h.angle) hr.1,shape_eq hc' hr.1,
    constant _ hr.1]
  simpa only [zero_mul,fixed] using he

theorem narrow (hr : r ∈ Ico (0:ℝ) 2) (hz : z r ≤ 3*s) (hs : 0 < s) :
    2-16*s < r := by
  have hb : den r ≤ 2 := by unfold den; nlinarith only [hr.1,hr.2]
  have he : 2 ≤ (3*s+1)*den r := by
    rw [z,w,sub_le_iff_le_add,← div_eq_mul_inv,div_le_iff₀ (Radial.den_pos _)] at hz
    exact hz
  have hh : 2 ≤ 3*s*2+den r :=
    he.trans (by linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 3*s)])
  unfold den at hh
  nlinarith only [hh,hr.1,hr.2,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam
end
