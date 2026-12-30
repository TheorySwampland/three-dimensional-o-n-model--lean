module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Collar.Barrier
import Mathlib.Tactic.Linarith

/-! Quantitative distances for the two collars. A common budget
of ten local radii contains both shells. Every near site has a gap
of at least one sixteenth of its local radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar

open Finset StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (place)
open Equator.Prior (flat)

variable {P A B : Finset Sweep.Site} {a : Site → ℝ} {r s : ℝ} {n : ℕ} {x y : Site}

def Slow (a : Site → ℝ) : Prop := ∀ x y, a x ≤ a y + dist x y

def Wide (P : Finset Sweep.Site) (a : Site → ℝ) : Prop := ∀ i ∈ P, 128 ≤ a (place i)

theorem close_mono (h : Wide P a) (hrs : r ≤ s) (hx : close P a r x) : close P a s x := by
  obtain ⟨p,hp,he⟩ := hx
  exact ⟨p,hp,he.trans (mul_le_mul_of_nonneg_right hrs (by linarith only [h p hp]))⟩

theorem close_band (h : Wide P a) (hs : Slow a) (hr : r ≤ 6)
    (hx : close P a r x) (hy : ¬ close P a (r+2) y) : a x ≤ 16 * dist x y := by
  obtain ⟨p,hp,he⟩ := hx
  have hv : (r+2)*a (place p) < path y p := lt_of_not_ge fun h' => hy ⟨p,hp,h'⟩
  have ha : 0 ≤ a (place p) := by linarith only [h p hp]
  linarith only [he,hv,path_le x y p,path_ge x p,hs x (place p),
    mul_le_mul_of_nonneg_right hr ha,ha]

namespace Band

variable {hP : P.Nonempty} (h : Band P A B a r)

include h in
theorem plane_gap (hs : Slow a) (hr : r ≤ 6) (x : Site) (hx : x ∈ flat A)
    (y : Site) (hy : y ∈ flat B) : a x ≤ 16 * dist x y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact close_band h.width hs hr (h.near i hi)
    (fun he => h.far j hj (close_mono h.width (by linarith) he))

include h in
theorem shell_inside (hr : r ≤ 6) (hx : x ∈ shell hP a n r) : close P a 10 x := by
  obtain ⟨p,hp,he⟩ := origin hP a (r+2) x
  have ha : 0 ≤ a (place p) := by linarith only [h.width p hp]
  exact ⟨p,hp,by linarith only [(abs_le.mp (mem_shell.mp hx).2.2).2,he,h.width p hp,
    mul_le_mul_of_nonneg_right hr ha]⟩

include h in
theorem shell_gap (hs : Slow a) (hr : r ≤ 6) (x : Site) (hx : x ∈ shell hP a n r)
    (y : Site) (hy : y ∈ flat A ∪ flat B) : a x ≤ 16 * dist x y := by
  obtain ⟨hl,hu⟩ := abs_le.mp (mem_shell.mp hx).2.2
  rcases mem_union.mp hy with hy|hy
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨p,hp,he⟩ := h.near i hi
    have ha : 0 ≤ a (place p) := by linarith only [h.width p hp]
    have hp' := height_le hP a (r+2) x hp
    have hm := path_le (place i) x p
    rw [dist_comm] at hm
    linarith only [he,hl,hp',hm,path_ge (place i) p,hs x (place i),hs (place i) (place p),
      mul_le_mul_of_nonneg_right hr ha,h.width p hp]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨p,hp,he⟩ := origin hP a (r+2) x
  have ha : 0 ≤ a (place p) := by linarith only [h.width p hp]
  have hv : (r+4)*a (place p) < path (place i) p :=
    lt_of_not_ge fun h' => h.far i hi ⟨p,hp,h'⟩
  linarith only [he,hu,hv,path_le x (place i) p,path_ge x p,hs x (place p),
    mul_le_mul_of_nonneg_right hr ha,h.width p hp]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar
end
