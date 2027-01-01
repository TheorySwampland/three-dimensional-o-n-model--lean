module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pass to connected pairs with both counterterms and measured observables still on the same physical lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

open Source.Expansion (raw)
variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

variable {p y₀ : Hole} {E A : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)

def linked (F : Frame) (u : ℝ) (f : Point 2 → ℝ) (X : Observable) (z : Site)
    (Y : Observable) :=
  cov F f (F.mask u 0 f X) (F.mask u z f (shift z Y))

namespace Contact

variable (h : Contact F G f g i B C H K r u)
include h

theorem central (hx : Local F u X L) :
    Link (K*L) (2*(r*(4*C))) (F.mean f (F.mask u 0 f X)) (G.mean g (G.mask u 0 g X)) := by
  simpa only [shift_zero] using h.mean hx 0

theorem connected (hx : Local F u X L) (hy : Local F u Y R)
    (hd : 10*(u+u) ≤ dist (F.position 0) (F.position z)) :
    Link (2*(K*L*(K*R))) (4*(r*(4*C))) (linked F u f X z Y) (linked G u g X z Y) := by
  obtain ⟨p,hp,hq,he,hv,hc⟩ := h.hole hx 0
  obtain ⟨q,hp',hq',he',hv',hc'⟩ := h.hole hy z
  have hg : F.position = G.position := by
    funext j n
    change Count.dilation (exp F.t) n j = Count.dilation (exp G.t) n j
    rw [h.time]
  have hh := h.toPair.joint h.pos hp hq hp' hq'
    (by rw [he,he']; exact hd) (by rw [he,he',← hg]; exact hd)
    ((by norm_num : (1:ℝ) ≤ 640).trans h.fine)
    (by rw [he,he']; exact h.two z)
  rw [he,hv,he',hv',shift_zero] at hh
  have hr := h.close.radius.1
  have hC := h.nonneg
  have hK := h.rate.pos
  have hL := hx.nonneg
  have hu := q.charge_nonneg
  have hi := hh.mono (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left hc hK.le)
      (mul_le_mul_of_nonneg_left hc' hK.le) (by positivity) (by positivity))
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*(r*(4*C))))
  have hj := hi.sub ((h.central hx).mul (h.mean hy z))
  rw [← two_mul,show 2*(r*(4*C))+2*(r*(4*C)) = 4*(r*(4*C)) by ring] at hj
  exact hj

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
