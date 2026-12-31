module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Supply.Shift

/-! A unit disk chart and its images at all scales. The physical
motions moving the center may depend on the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Critical.Interaction Real Set Metric MeasureTheory
open Planar.Recovery.Plane (space)
open Level.Even.Sign (antipode)
open Disk (shiftKeeps scale_keeps toDisk)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (standard)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {Q : FieldLaw 2} {c Δ s R : ℝ} {d : Law Q c Δ} {k : Keeps Q antipode}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {j : space Q →ₗᵢ[ℂ] H}

structure Placement (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (U : Motion H)
    (d : Law Q c Δ) (k : Keeps Q antipode) : Prop where
  unit : j (Planar.Recovery.Plane.vacuum Q) = G.vacuum
  angular : AngleReach j (standard G.base.1 G.base.2) d.tilts
  sign : ∀ z, U (j z) = j (k.act z)
  invert : Disk.Covers d.scales d.conformal d.plane G j
  translate : Supply.Slides d.conformal G j
  scale : ∀ t : ℝ, ∀ ht : 0 < t, ∃ v : Motion H, v G.vacuum = G.vacuum ∧
    (∀ x, v (j x) = j ((scale_keeps d.scales ht).act x)) ∧
    ∀ b : ℝ, 0 < b → conjugate v (planeNet G.net (ball 0 b)) = planeNet G.net (ball 0 (t*b))

namespace Placement

variable (g : Placement G j U d k)

def half : Chart (G.net.cut 0) G.vacuum U (generators j c) d k :=
  ⟨j,G.base.1,G.base.2,g.unit,rfl,g.angular,fun _ => g.sign _⟩

local notation "P" => planeNet G.net
local notation "C" => toDisk d.scales d.conformal d.plane one_pos

include g

theorem disk : ∃ b : Chart (P (ball 0 1)) G.vacuum U (generators j c) d k,
    ∀ x, b.embed x = j (C x) := by
  obtain ⟨v,hv,hm,hj⟩ := g.invert one_pos
  have ha := inversion k g.sign hv d (Disk.pole 1) (Disk.circle_pos one_pos) hj
  exact ⟨g.half.moved ha hm,hj⟩

theorem normalized (hs : 0 < s) :
    ∃ b : Chart (P (ball 0 s)) G.vacuum U (generators j c) d k,
      ∀ x, b.embed x = j ((scale_keeps d.scales hs).act (C x)) := by
  obtain ⟨b,hb⟩ := g.disk
  obtain ⟨v,hv,hj,hm⟩ := g.scale s hs
  have he := hm 1 one_pos
  rw [mul_one] at he
  refine ⟨b.moved (dilation k g.sign hv c d.scales hs hj) he,fun x => ?_⟩
  exact (congrArg v (hb x)).trans (hj _)

theorem move_chart (w : ℂ) (hR : 0 < R) (hs : 0 < s)
    (b : Chart (P (ball 0 s)) G.vacuum U (generators j c) d k)
    (L : space Q → space Q) (hb : ∀ x, b.embed x = j (L x)) :
    ∃ e : Chart (P (ball w (s*R))) G.vacuum U (generators j c) d k,
      ∀ x, e.embed x = j ((shiftKeeps d.conformal w).act ((scale_keeps d.scales hR).act (L x))) := by
  obtain ⟨v,hv,hj,hm⟩ := g.scale R hR
  obtain ⟨u,hu,hn,hi⟩ := g.translate w (s*R)
  have he := hm s hs
  rw [mul_comm R s] at he
  let e := b.moved (dilation k g.sign hv c d.scales hR hj) he
  refine ⟨e.moved (translation k g.sign hu c d.conformal w hi) hn,fun x => ?_⟩
  exact (congrArg u ((congrArg v (hb x)).trans (hj _))).trans (hi _)

end Placement
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
