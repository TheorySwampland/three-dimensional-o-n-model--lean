module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Chart.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Sector
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Ring

/-! The normalized exterior curve supplies the same preparation
on each smaller disk at any positive physical scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Critical.Interaction Real Set Metric MeasureTheory
open Planar.Recovery.Plane (space)
open Level.Even.Sign (antipode)
open Disk (shiftKeeps scale_keeps toDisk)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cayley (curve)
open scoped Pointwise

variable {Q : FieldLaw 2} {c Δ s R l₀ q : ℝ} {d : Law Q c Δ} {k : Keeps Q antipode}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {j : space Q →ₗᵢ[ℂ] H}

def normalized (d : Law Q c Δ) (k : Keeps Q antipode) (a : Quadrant Q c) (s : ℝ) :=
  part k (curve d a s).val.wave

structure Bounds (d : Law Q c Δ) (k : Keeps Q antipode) (q : ℝ) : Prop where
  mild : ∀ a, Gap.Mild (normalized d k a) q
  mirror : ∀ a b, Gap.Reflects (normalized d k a) (normalized d k b)

local notation "P" => placed (planeNet G.net) l₀
local notation "C" => toDisk d.scales d.conformal d.plane one_pos

theorem position (hl₀ : 0 < l₀) (w : ℂ) (s : ℝ) :
    P (ball w s) = planeNet G.net (ball (l₀ • w) (l₀*s)) := by
  change planeNet G.net (l₀ • ball w s) = _
  rw [smul_ball hl₀.ne',Real.norm_of_nonneg hl₀.le]

theorem Placement.path (g : Placement G j U d k) (hl₀ : 0 < l₀) (p : ℂ) (hR : 0 < R)
    (b : Bounds d k q) : Nonempty (Path P G.vacuum U (generators j c) d k p R q) := by
  have h := mul_pos hl₀ hR
  let L := fun x => j ((shiftKeeps d.conformal (l₀ • p)).act ((scale_keeps d.scales h).act x))
  have hf : ∃ v : Chart (P (ball p R)) G.vacuum U (generators j c) d k,
      ∀ x, v.embed x = L (C x) := by
    rw [position hl₀]
    obtain ⟨v,hv⟩ := g.disk
    rw [← one_mul (l₀*R)]
    exact g.move_chart (l₀ • p) h one_pos v C hv
  obtain ⟨v,hv⟩ := hf
  refine ⟨⟨v,curve d,Cayley.first d,?_,b.mild,b.mirror⟩⟩
  intro s hs
  have hg : ∃ r : Chart (P (ball p (s*R))) G.vacuum U (generators j c) d k,
      ∀ x, r.embed x = L ((scale_keeps d.scales hs.1).act (C x)) := by
    rw [position hl₀,mul_left_comm l₀ s R]
    obtain ⟨r,hr⟩ := g.normalized hs.1
    exact g.move_chart (l₀ • p) h hs.1 r _ hr
  obtain ⟨r,hr⟩ := hg
  exact ⟨r,fun a => by rw [hv,hr,Cayley.fixed d k a hs]⟩

theorem Placement.sector (g : Placement G j U d k) (hl₀ : 0 < l₀)
    (m : Seamless P) (hΩ : ‖G.vacuum‖ = 1) (hu : U G.vacuum = G.vacuum)
    (hm : ∀ E, conjugate U (planeNet G.net E) = planeNet G.net E)
    (hq : 1 < q) (hq' : q ≤ 2) (b : Bounds d k q) :
    Gap.Sector P G.vacuum U (generated (generators j c)) q :=
  Scalar.sector m hΩ hu (fun _ => hm _) hq hq' (fun p _ hR => g.path hl₀ p hR b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
