module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform prices at the terminal, interior and pivot stages of
a sweep, allowing a straight line at either crossing. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Metric Real Set
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal
open Pivot (strip swing sector watch cone position position_mem position_zero position_succ strip_anti)
open Pivot.Strip (strip_rim)

variable {D W : Set ℂ} {r l s g t a C : ℝ}

namespace Strip

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H}

variable (p : Pivot.Strip D W r l s g) (h : Route D r l g) (m : Seamless (planeNet G.net))
    (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (hd : Seam (planeNet G.net) (frontier D)) (hw : Seam (planeNet G.net) (frontier W))
    (hu : Seam (planeNet G.net) (frontier (Pivot.sector D r l))) (hc : Pivot.Uniform x (planeNet G.net) C)

include p h m hr v hd hw hu hc

theorem pay_end :
    chargeAt x ((fun t : ℝ => planeNet G.net (Pivot.strip D W r l t)) r) ((fun t : ℝ => planeNet G.net (Pivot.strip D W r l t)) (Pivot.position r 0)) (planeNet G.net (Pivot.watch D W (Pivot.cone s g) r l)) ≤ ENNReal.ofReal C := by
  have hp := p.size.1
  let a := r/10000
  have ha : 0 < a := by unfold a; positivity
  rw [position_zero]
  have h₀ : Shoulder (Pivot.strip D W r l r) (r:ℂ) 1 a (-1) :=
    h.first.change fun _ => p.end_left rfl
  have h₁ : Passage (planeNet G.net) (Pivot.strip D W r l r) (Pivot.strip D W r l (r-a))
      (planeNet G.net (Pivot.watch D W (Pivot.cone s g) r l)) (r:ℂ) a := by
    refine ⟨ha,p.strip_open _,p.strip_open _,strip_anti _ _ _ _ (sub_le_self _ ha.le),
      Pivot.Strip.strip_rim m hr hd hw hu r,?_,m.planar.locality (Pivot.Strip.far _)⟩
    exact p.short_step hp (by unfold a; linarith only [hp]) le_rfl
  refine h₁.round m hr v (by norm_num) h₀ ?_
  intro A ho he h₂ hk
  obtain ⟨g',hg⟩ := terminal_pair p rfl ho he hk
  refine hc.chart_step m v g' hg ?_ ?_ h₂.rim h₂.last h₂.lower ?_ h₂.apart
    (m.planar.locality (p.right_frame (t := r) ⟨hp,le_rfl⟩ (by linarith only [hp])))
  · rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
    linarith only [p.size.2]
  · linarith only [p.size.2]
  rw [show 24*(r/10000)/4 = 6*(r/10000) by ring]
  exact h₂.central

theorem pay_step (n : ℕ) :
    chargeAt x ((fun t : ℝ => planeNet G.net (Pivot.strip D W r l t)) (Pivot.position r n)) ((fun t : ℝ => planeNet G.net (Pivot.strip D W r l t)) (Pivot.position r (n+1))) (planeNet G.net (Pivot.watch D W (Pivot.cone s g) r l)) ≤ ENNReal.ofReal C := by
  have ht := position_mem p.size.1 n
  obtain ⟨a,ha,h₁,h₂⟩ := h.middle _ ht
  have hi := interior_sides p ht ha h₁ h₂
  rw [position_succ]
  refine step hc (U := Pivot.strip D W r l (Pivot.position r n-Pivot.position r n/10^12)) (Z := planeNet G.net (Pivot.watch D W (Pivot.cone s g) r l)) m v hr hi ?_ ?_ (strip_rim m hr hd hw hu _)
    (p.strip_open _) (strip_anti _ _ _ _ (by linarith only [ht.1]))
    (p.short_step (a := a) (b := Pivot.position r n-Pivot.position r n/10^12) ht.1 ha.1 (by linarith only [ha.1])) (m.planar.locality (Pivot.Strip.far _))
    (m.planar.locality (p.right_frame (a := 24*a) (t := Pivot.position r n) ⟨ht.1,by linarith only [ht.2,p.size.1]⟩
      (by linarith only [ha.2,ht.1])))
  · rw [Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    linarith only [ht.2,p.size.2]
  linarith only [ht.2,p.size.2,ha.2]

theorem pay_last (ht : t ∈ Ioc 0 (g/100)) :
    chargeAt x ((fun t : ℝ => planeNet G.net (Pivot.strip D W r l t)) t) ((fun t : ℝ => planeNet G.net (Pivot.strip D W r l t)) 0) (planeNet G.net (Pivot.watch D W (Pivot.cone s g) r l)) ≤ ENNReal.ofReal C := by
  have hi := last_sides p ht (h.last _ ht)
  exact step hc (U := Pivot.strip D W r l 0) (Z := planeNet G.net (Pivot.watch D W (Pivot.cone s g) r l)) m v hr hi (by norm_num) (by linarith only [ht.2,p.inside,p.small,p.size.2])
    (strip_rim m hr hd hw hu _) (p.strip_open _) (strip_anti _ _ _ _ ht.1.le)
    (p.last_step ht.1) (m.planar.locality (Pivot.Strip.far _))
    (m.planar.locality (p.last_frame (a := 24*t) (by linarith only [ht.1,ht.2])))

end Strip
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
