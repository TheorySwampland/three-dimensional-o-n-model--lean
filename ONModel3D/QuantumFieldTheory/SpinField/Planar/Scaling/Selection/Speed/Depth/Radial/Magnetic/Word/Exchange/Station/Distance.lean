module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Joint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A translation by the parent reference distance separates the complete physical reports even if each center was rounded independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis)
open Expense (StateSpace Position pointKernel)
open Entry (sample Output)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m j d k n n' : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {Q : Model (StateSpace A m j)}
    {mark : Fin 2 → A → ℝ} {r s M B E Z : ℝ} {a b : Direction}
    {p u : Site}
local notation "S" => box (extentBox m j)

open Exchange.Projection (Bounds Link Projected)
variable {q : Bounds k} {x₀ x₁ x₂ : Point K j d}

structure Distance (m d n n' : ℕ) : Prop where
  lower : width m*n ≤ n'
  upper : n' < width m*(n+1)
  wide : 4*d ≤ n'

def endOffset (h : Distance m d n n') : Offset m :=
  ⟨axis n'-width m • axis n,mem_box_norm.mpr ((Annulus.axial_offset h.lower h.upper).trans
    (Nat.cast_le.mpr (by omega)))⟩

theorem Distance.positive (h : Distance m d n n') (t : Point K j d) : 0 < n := by
  by_contra! he
  have hh := t.position.room.fits
  have hl : 32*width m ≤ d := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right 32 (Layout.Room.positive j))).trans hh
  have := h.upper
  rw [show n = 0 by omega,zero_add,mul_one] at this
  have := h.wide
  omega

theorem Distance.apart (h : Distance m d n n') (t v : Point K j d)
    (he : v.parent = t.parent + axis n) :
    Disjoint t.large v.large := by
  have hh : 32*width m ≤ d := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right 32 (Layout.Room.positive j))).trans
      t.position.room.fits
  have h₁ : 3*d + 4*width m < width m*n := by
    have := h.wide
    have hv := h.upper
    rw [Nat.mul_add,Nat.mul_one] at hv
    omega
  have h₂ : 3*(d:ℝ)+4*width m < ((width m*n:ℕ):ℝ) := by exact_mod_cast h₁
  have h₃ : width m • axis n =
      (v.site - t.site) + ((t.site - width m • t.parent)-(v.site - width m • v.parent)) := by
    rw [he,smul_add]
    abel
  have h₄ := (norm_add_le (v.site-t.site) _).trans
    (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add t.close v.close)))
  rw [← h₃,Annulus.axis_mul,Magnet.norm_axis] at h₄
  exact Projection.disjoint t.position v.position
    (by linarith only [h₂,h₄,Nat.cast_nonneg (α := ℝ) d])

variable [Nonempty A]

theorem Distance.link (h : Distance m d n n') (t v : Point K j d)
    (he : v.parent = t.parent + axis n) (hc : Meet.Mixing.Interior K)
    (hs : StableLaw K (Layout.budget m 1) j k q.r (Wedge.tolerance k) q.τ Q)
    (ht : StableLaw K (Layout.budget m 1) j k q.s (Wedge.tolerance k) q.τ Q)
    {i : Fin 2}
    (hp : testNorm k q.r (Q.law (t.raised mark b i * v.raised mark b i)-1) ≤ q.E/2) :
    Link q Q (t.sensor hc) (v.sensor hc) t.large v.large (t.raised mark b i) (v.raised mark b i) :=
  Projection.link t.position v.position hc hs ht (h.apart t v he) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station
end
