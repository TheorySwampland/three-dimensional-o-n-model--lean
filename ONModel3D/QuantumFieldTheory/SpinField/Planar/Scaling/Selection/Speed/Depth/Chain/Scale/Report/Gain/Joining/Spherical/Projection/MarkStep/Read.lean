module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Independent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the original charts on both sides of the cut with all native tags retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

namespace Cut


variable {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ : ℝ}
open Arm (grow Anchor)
namespace Setup

variable (p : Grade.Sample l b η C A Δ) (h : Setup M K t α ρ n U g O)
    {z : Anchor U} (a : Available M U w z α ρ n g O)
include h a

theorem exterior_read (hf : Packed M f) (hs : Separated M f O) (hc : OpenAt M w f) :
    (union f O).value (Graph.chosen M.guard F.ratio.val (union f O)) b p.L p.D F =
      p.L (f.state w b p.L p.D F * O.state w b p.L p.D F) := by
  have hu := hf.union h.remote hs
  rw [Graph.independence p h.ready.fit hu.safety M.spacing hu.internal a.unit
    (combine hc a.outside) hu.small,Graph.value,
    factorize b p.L p.D h.ready.fit hf h.remote hs a.unit hc a.outside]

theorem joint {m : ℕ} (hm : m ≤ n+1) :
    let G := grow U z α m g
    (union G O).value (Graph.chosen M.guard F.ratio.val (union G O)) b p.L p.D F =
      p.L (G.state w b p.L p.D F * O.state w b p.L p.D F) :=
  exterior_read p h a (h.packed z hm) (h.exterior z hm) (h.clear a hm)

theorem receive (j : Fin F.ends.count) :
    let f := image z ρ t (F.ends.inner j)
    (union f O).value (Graph.chosen M.guard F.ratio.val (union f O)) b p.L p.D F =
      p.L (O.state w b p.L p.D F * Mark.word ℝ (f.place w)) := by
  have hd (i) : QFTInfra.Foundation.radius ((F.ends.inner j).point i) ≤ 4 :=
    (h.ready.fit.low j i).le.trans (by norm_num)
  have hf := h.pattern z hd (h.ready.fit.inner j)
  have hc := (h.range z hd).openAt a.room
  dsimp only
  rw [exterior_read p h a hf (h.remote_pattern z hd) hc,
    ordinary b p.L p.D h.ready.fit (legal h.ready.fit hf a.unit hc) (fun _ => rfl),mul_comm]

theorem send (j : Fin F.ends.count) :
    let f := image z ρ t (F.ends.outer j)
    let G := grow U z α n g
    (union G f).value z.pole b p.L p.D F =
      p.L (G.state w b p.L p.D F * Mark.word ℝ (f.place w)) := by
  have hd (i) := (h.ready.fit.high j i).2.le
  have hf := h.pattern z hd (h.ready.fit.outer j)
  have hc := (h.range z hd).openAt a.room
  have hs := h.local_pattern z (h.ready.fit.high j)
  have hg := h.packed z (Nat.le_succ n)
  have hh := h.clear a (Nat.le_succ n)
  have hu := hg.union hf hs
  have hv := (h.inner z (le_refl n)).openAt
    (show ρ.val/4 ≤ dist U (-z.pole) by linarith only [z.length,h.short])
  have hx := (h.range z hd).openAt (h.limit.trans z.length)
  dsimp only
  rw [Graph.same_value p h.ready.fit hu.safety M.spacing hu.internal z.norm
    (combine hv hx) a.unit (combine hh hc),Graph.value,
    factorize b p.L p.D h.ready.fit hg hf hs a.unit hh hc,
    ordinary b p.L p.D h.ready.fit (legal h.ready.fit hf a.unit hc) (fun _ => rfl)]

end Setup
end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
