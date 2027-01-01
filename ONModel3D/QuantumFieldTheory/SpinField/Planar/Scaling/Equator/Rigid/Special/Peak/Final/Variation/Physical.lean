module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place the scalar arms and the moving optical line on the same measured
lattice frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Transport
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Source.Expansion (counter counter_nonneg)
open Peak (Sample)
variable {s : Scene hν hS hp} {r : Rates} {δ δ₀ C₀ m ε B C A K U D X : ℝ}
    {n : ℕ} {z : Sample}
open Equator.Quiet.Profile (codim)
variable {P : Pricing ν (enlarged B)} {T : Rate ν}

namespace Margin

variable (h : Margin s r δ B A C U n P T (s.depth z.L z.R z.j))
include h

theorem stage (hw : Width r δ) (hz : s.Valid z)
    (hn : 103+100*epsilon r δ ≤ (↑(n+1 : ℕ) : ℝ)*epsilon r δ)
    (ha : Uniform ν (n+1) A) (hc : Graph ν (enlarged B) C)
    (hy : Source.Cloud.Slice (s.frame r z.L z.R z.j) s.initial.g.cost (s.size z) z.ν
      (s.initial.g.c*s.depth z.L z.R z.j) (s.window r z.L z.R z.j).v)
    (hi : |(s.frame r z.L z.R z.j).correction 1 0 0| ≤ U * s.size z) :
    let m := s.depth z.L z.R z.j
    Stage (s.frame r z.L z.R z.j) P (s.window r z.L z.R z.j)
      (exp (epsilon r δ*m)) (exp (8*δ*r.b₂*m)) m A C (exp m) n := by
  intro m
  let F := s.frame r z.L z.R z.j
  let w := s.window r z.L z.R z.j
  let X := exp m
  have hr : F.Ready P w.v := h.ready hw hz
  obtain ⟨hd,hv⟩ := h.scales hw
  have hx : 2000 ≤ X := hd.large
  obtain ⟨hu,hs,hg,hL,hL',_⟩ := h.windows hw
  have he := hw.growth h.depth
  have h₀ : 2 ≤ exp (epsilon r δ*m) := by linarith only [h.bound]
  have h₁ : Power X 1 |codim F.ν F.t| :=
    hd.mono (abs_nonneg _) ((ha.value F.t).trans h.optical)
  have h₂ : Power X 1 (s.size z) :=
    Power.base hx hy.size.le ((amplitude hz h.depth).trans h.signal)
  have h₃ : |F.correction 1 0 0 / s.size z| ≤ U := by
    rw [abs_div,abs_of_pos hy.size,div_le_iff₀ hy.size]
    exact hi
  have h₄ : Power X 1 (64^4*s.initial.g.cost) :=
    Power.base hx (mul_nonneg (by norm_num) s.initial.g.cost_pos.le) h.charge
  have h₅ : Power X 1 (Source.Expansion.counter T s.initial.g.cost U) :=
    Power.base hx (counter_nonneg ..) h.counter
  have hp := Power.base hx P.wall.pos.le h.scalar
  refine ⟨hc,ha,aperture hy hr hu hs hp h₄ h₂ hv h₅ h₁ h₃,
    aperture hy hr le_rfl hr.small hp h₄ h₂ hv h₅ h₁ h₃,hu,hg,hL,
    Power.base hx (zero_le_one.trans hL) hL',hd,h.bound,h.base,h.optical,
    (reserve h₀).trans he,he,h.length,Power.base hx (Nat.cast_nonneg _) h.order,
    Power.base hx (zero_le_one.trans hc.cost) h.volume,
    Power.base hx P.sensor.positive.le h.point,?_,absorb h.depth hn⟩
  change Power X 6 ((w.v^2)^3)⁻¹
  rw [← pow_mul,← inv_pow]
  exact hv.pow 6

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
