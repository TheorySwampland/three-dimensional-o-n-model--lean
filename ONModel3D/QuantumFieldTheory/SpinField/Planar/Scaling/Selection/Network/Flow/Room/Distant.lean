module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Beyond
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Supply the three inputs to the exterior integral. In each case the density price includes the same boundary point as the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

namespace Ample

variable (h : Ample F N K) (hf : Fit F) (hp : Slot.Placement F (1/3))
include h hf hp

theorem exterior {S : Set (Point 2)} (hw : Proper F w)
    (hl : ∀ i, LocalAt F.protect F.ratio.val s (w.2 i))
    (hd : s.2.val ≤ F.ratio.val * breadth F.ratio.val (pad w q).2)
    (hs : ∀ y ∈ S, Beyond F N s y) : Region F N K w (pad w q) S 1 := by
  refine ⟨hw,fun y hy => h.around hf hp hw ((hs y hy).avoids h.margins hf hl),
    fun hn y hy => h.spot_pad hn ((hs y hy).small h.margins hf hl hn hd),
    fun hn => h.ball hn (x := s.1) s.2.property (fun y hy => ?_)
      (fun y hy => (hs y hy).bound h.margins hf hl hn)⟩
  have hb := mul_pos (pow_pos F.period_pos N.hollow) F.ratio.property
  have hu : F.period^N.hollow * F.ratio.val ≤ extent F N :=
    le_trans (by linarith only [hb]) (far_extent F N)
  exact (hs y hy).upper.trans_le (mul_le_mul_of_nonneg_right hu s.2.property.le)

theorem wrap_region (hc : Enclosure F w q) (n : ℕ) :
    let v := Frame.wrap ((w,q),n)
    Region F N K v (pad v q)
      {y | (((w,q),n),y) ∈ F.beyond N (Prod.snd : Hulled → Sphere) 0} 1 := by
  exact h.exterior hf hp (hc.wrap n) (hc.local_at hf n)
    (top_breadth F q q n (le_mul_of_one_le_left q.2.property.le F.ratio_ge)
      (Below.right _ _ _)) (fun _ hy => beyond_zero hy)

theorem shells_region (hq : ∃ p : ℤ, q.2.val = F.period^p) (w : Family) (n : ℕ) :
    Region F N K (ring q n) (pad (ring q n) q)
      {y | (((w,q),n),y) ∈ F.beyond N (Prod.snd : Hulled → Sphere) 0} 1 := by
  exact h.exterior hf hp (proper_ring hq n) (ring_local (of_fit hf) (line_out F.ratio_ge q n))
    (top_breadth F q q n (le_mul_of_one_le_left q.2.property.le F.ratio_ge)
      (Below.refl _ _)) (fun _ hy => beyond_zero hy)

theorem core_region (hq : ∃ p : ℤ, q.2.val = F.period^p)
    (b : Fin F.ends.count) (n : ℕ) :
    let v := F.core' b (q,n)
    Region F N K v (pad v q) {y | ((q,n),y) ∈ F.beyond N id 1} 1 := by
  have hc := core_enclosure hf hp hq b
  exact h.exterior hf hp (hc.wrap n) (hc.local_at hf n)
    (top_breadth F q (resize F.ratio q) n le_rfl (Below.right _ _ _))
      (fun _ hy => beyond_one hy)

end Ample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
