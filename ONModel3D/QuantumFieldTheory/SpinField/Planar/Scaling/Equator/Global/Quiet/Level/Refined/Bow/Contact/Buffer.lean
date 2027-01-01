module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Panel
import Mathlib.Tactic.Linarith

/-! Each moving disk contains a fixed metric neighbourhood of
its earlier section. This condition is preserved by the operations
used to form all the sweep regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Set Metric Real
open Latitude (belt widths)
open Bow.Fan (Chart Data post size exit line)

def Buffer (X : ℝ → Set ℂ) :=
  ∀ r ∈ widths, ∀ s ∈ widths, r < s →
    ∀ x ∈ X r, ∀ y : ℂ, dist y x ≤ (s-r)/500 → y ∈ X s

variable {X Y : ℝ → Set ℂ} {θ d r s u : ℝ}

theorem Buffer.union (ha : Buffer X) (hb : Buffer Y) : Buffer (fun r => X r ∪ Y r) :=
  fun _ hr _ hs h x hx y hy => hx.imp
    (fun hi => ha _ hr _ hs h x hi y hy) (fun hi => hb _ hr _ hs h x hi y hy)

theorem Buffer.inter (ha : Buffer X) (hb : Buffer Y) : Buffer (fun r => X r ∩ Y r) :=
  fun _ hr _ hs h x hx y hy => ⟨ha _ hr _ hs h x hx.1 y hy,hb _ hr _ hs h x hx.2 y hy⟩

theorem single (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (u : ℝ) :
    Buffer (fun r => cap (θ,r) d u) := by
  intro r hr s hs he x hx y hy
  have h := Data.mk ht hd hr
  have k := Data.mk ht hd hs
  change x ∈ cap (θ,r) d u at hx
  change y ∈ cap (θ,s) d u
  rw [h.disk,mem_ball] at hx
  rw [k.disk,mem_ball]
  change dist y (post θ d u s) < _
  change dist x (post θ d u r) < _ at hx
  linarith only [dist_triangle y x (post θ d u s),
    dist_triangle x (post θ d u r) (post θ d u s),hy,hx,h.travel k he u,(h.increase k he).1,he]

theorem outer (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (b u : ℝ) :
    Buffer (fun r => upper (θ,r) d b u) := by
  rintro r hr s hs he x ⟨v,hv,hx⟩ y hy
  exact ⟨v,hv,single ht hd v _ hr _ hs he x hx y hy⟩

theorem inner (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (b u : ℝ) :
    Buffer (fun r => lower (θ,r) d b u) :=
  fun _ hr _ hs he x hx y hy v hv => single ht hd v _ hr _ hs he x (hx v hv) y hy

theorem advance (h : Data θ d r) (k : Data θ d s) (he : r < s) (u v : ℝ) :
    (s-r)/500 < exit θ d u v s - exit θ d u v r := by
  have ho : Fan.point θ d u v r ∈ ball 0 2 :=
    mem_ball_zero_iff.mpr ((h.point_norm u v).trans_lt
      ((h.ray_bounds u v).2.trans_lt (by norm_num)))
  have ht := h.motion k he ho u
  rw [Fan.power,h.ray,sub_self,zero_add,Fan.point,k.along] at ht
  have hm := (h.advance k he u v).1
  have hb := mul_le_mul_of_nonneg_left (neg_one_le_cos (v-u)) k.offset_bounds.1.le
  have hh : exit θ d u v s + exit θ d u v r - 2*Fan.offset θ d s*cos (v-u) ≤ 2 := by
    linarith only [(h.ray_bounds u v).2,(k.ray_bounds u v).2,k.offset_bounds.2,hb]
  linarith only [ht,mul_le_mul_of_nonneg_left hh hm.le,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
