module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed frame around each displaced mark. Inside this
frame the new condition agrees exactly with the new disk or
the exterior of its closure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut

open Set Metric

structure Mark (N : Set ℂ) (c : ℂ) (d b s : ℝ) (z : ℂ) where
  point : ℂ
  center : ℂ
  radius : ℝ
  side : Set ℂ
  close : dist point z = s
  edge : dist point center = radius
  room : b*d ≤ radius
  shape : side = ball center radius ∨ side = (closedBall center radius)ᶜ
  local_eq : bed N c d s ∩ ball point (b*d) = side ∩ ball point (b*d)

namespace Chart

variable {N : Set ℂ} {c p x y z : ℂ} {d b s R : ℝ} {k : ℕ} (g : Chart N c d b k)

theorem data (hz : z ∈ g.cross.points) (hp : dist z p = R) (hr : 100*b*d ≤ R)
    (hs : s ≤ b*d) (hy : dist y z = s) (hx : x ∈ ball y (b*d)) :
    dist x z + s < 100*b*d ∧ dist x c + s < d ∧ s < dist x p := by
  have h := dist_triangle x y z
  have he := dist_triangle z x p
  rw [dist_comm z x] at he
  have h₀ := mul_pos g.pos g.size
  have hd : dist x z < 2*(b*d) := by linarith only [h,hy,mem_ball.mp hx,hs]
  refine ⟨by linarith only [hd,h₀,hs],?_,by linarith only [he,hp,hd,hr,h₀,hs]⟩
  linarith only [dist_triangle x z c,g.cross.mid.2,g.cross.on z hz,hd,g.budget,hs,g.size]

theorem displaced (hz : z ∈ g.cross.points) (hs : 0 ≤ s) (ht : s ≤ b*d) :
    Nonempty (Mark N c d b s z) := by
  obtain ⟨p,R,hr,hp,hN⟩ := g.circle z hz
  have h₀ := mul_pos g.pos g.size
  have h₁ : 0 < dist z p := by linarith only [hr,hp,h₀]
  rcases hN with hN|hN
  · have hd : dist (shift z p (-s)) z = s := by rw [shift_dist _ h₁,abs_neg,abs_of_nonneg hs]
    have he : dist (shift z p (-s)) p = R-s := by
      rw [shift_radial h₁ (by linarith only [hr,hp,h₀,ht]),hp,sub_eq_add_neg]
    refine ⟨⟨_,p,R-s,ball p (R-s),hd,he,by linarith only [hr,h₀,ht],Or.inl rfl,?_⟩⟩
    ext x
    simp only [mem_inter_iff]
    refine and_congr_left fun hx => ?_
    obtain ⟨ha,hc,hw⟩ := g.data hz hp hr ht hd hx
    exact (local_bed g.opened hN ha hc).trans (closed_inside hs hw)
  have hd : dist (shift z p s) z = s := by rw [shift_dist _ h₁,abs_of_nonneg hs]
  have he : dist (shift z p s) p = R+s := by rw [shift_radial h₁ (add_nonneg h₁.le hs),hp]
  refine ⟨⟨_,p,R+s,(closedBall p (R+s))ᶜ,hd,he,by linarith only [hr,h₀,hs],Or.inr rfl,?_⟩⟩
  ext x
  simp only [mem_inter_iff]
  refine and_congr_left fun hx => ?_
  obtain ⟨ha,hc,hw⟩ := g.data hz hp hr ht hd hx
  exact (local_bed g.opened hN ha hc).trans (closed_outside hs hw)

abbrev Marks (s : ℝ) := ∀ i : ↥g.cross.points, Mark N c d b s i.val

def place (hs : 0 ≤ s) (ht : s ≤ b*d) : g.Marks s :=
  fun i => Classical.choice (g.displaced i.property hs ht)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut
end
