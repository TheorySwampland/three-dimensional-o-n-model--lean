module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Coordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The seed is short enough for one hemispherical estimate
and long enough for the two pivot disks used from then on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Biarc

def start (c a s : ℝ) := axisX (c-a-s/2)
def stop (c a s : ℝ) := axisX (c+a+s/2)

structure Size (c a s w p m : ℝ) : Prop where
  center : c ∈ Icc (3/2:ℝ) (5/2)
  span : a ∈ Ioc (0:ℝ) (1/10^40)
  depth : s ∈ Ioc (0:ℝ) (1/10^40)
  thickness : 0 < w
  pitch : 10^16*p = s
  slope : m*p = w
  flat : m ≤ 1/10^40

variable {c a s w p m r : ℝ} {z : ℂ}

namespace Size

variable (h : Size c a s w p m)
include h

theorem small : 0 < p := by linarith only [h.depth.1,h.pitch]

theorem rising : 0 < m :=
  pos_of_mul_pos_left (h.slope.trans_gt h.thickness) h.small.le

theorem narrow : w ≤ p/10^40 := by
  linarith only [h.slope,mul_le_mul_of_nonneg_right h.flat h.small.le]

theorem width : w ≤ s/10^56 := by linarith only [h.narrow,h.pitch]

theorem endpoints : c-a-s/2 ∈ Icc (7/5:ℝ) (13/5) ∧ c+a+s/2 ∈ Icc (7/5:ℝ) (13/5) := by
  constructor <;> constructor <;>
    linarith only [h.center.1,h.center.2,h.span.1,h.span.2,h.depth.1,h.depth.2]

theorem length : s/4 ≤ stop c a s-start c a s ∧ stop c a s-start c a s ≤ 4*(a+s) := by
  have hx : 1 ≤ c-a-s/2 := by linarith only [h.endpoints.1.1]
  have hy : c-a-s/2 ≤ c+a+s/2 := by linarith only [h.span.1,h.depth.1]
  unfold stop start
  exact ⟨by linarith only [gain (zero_lt_one.trans_le hx) hy,h.span.1],
    by linarith only [travel hx hy,h.depth.1]⟩

theorem window (hz : z ∈ room c a s) :
    z.re ∈ Icc (1:ℝ) 3 ∧ |z.im| ≤ s ∧ 1/4 < stereo z 1 := by
  have hx : z.re ∈ Icc (1:ℝ) 3 := by
    constructor <;> linarith only [(abs_lt.mp hz.1).1,(abs_lt.mp hz.1).2,h.center.1,
      h.center.2,h.span.2,h.depth.2]
  have hy : |z.im| ≤ s := abs_le.mpr ⟨by linarith only [hz.2.1,h.depth.1],
    by linarith only [hz.2.2,h.depth.1]⟩
  exact ⟨hx,hy,stereo_lower hx (hy.trans (by linarith only [h.depth.2]))⟩

theorem inside (hz : z ∈ box c (a+s/3) 0 w) : z ∈ room c a s :=
  ⟨by linarith only [hz.1,h.depth.1],by linarith only [hz.2.1,h.depth.1],
    by linarith only [hz.2.2,h.width,h.depth.1]⟩

theorem covered (hr : stop c a s ≤ r) (hz : z ∈ box c (a+s/3) 0 w) :
    z ∈ profile (start c a s) r w m ∩ room c a s := by
  have hJ := h.inside hz
  have hx := (h.window hJ).1.1
  have hz' := zero_lt_one.trans_le hx
  have hh := along_bounds hx (show |z.im| ≤ w by rw [abs_of_pos hz.2.1]; exact hz.2.2.le)
    (by linarith only [h.width,h.depth.2])
  refine ⟨advance hz' h.rising h.slope ?_ ?_ (hz.2.2.trans_le (le_mul_of_one_le_right
    h.thickness.le hx)),hJ⟩
  · have hy : c-a-s/2 ≤ z.re := by linarith only [(abs_lt.mp hz.1).1,h.depth.1]
    have hi := gain (by linarith only [h.endpoints.1.1] : 0 < c-a-s/2) hy
    unfold start
    linarith only [hh.1,hi,(abs_lt.mp hz.1).1,h.pitch,h.small]
  have hy : z.re ≤ c+a+s/2 := by linarith only [(abs_lt.mp hz.1).2,h.depth.1]
  have hi := gain hz' hy
  unfold stop at hr
  linarith only [hh.2,hi,(abs_lt.mp hz.1).2,h.pitch,h.small,h.narrow,hr]

end Size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
