module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Receive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Realize the sensor and comparison constants uniformly over one admissible visit. -/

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

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Peak (Sample)
open Peak.Curvature (atStep scale)
variable {r : Rates} {j : ℕ} {q : Sample}

open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame.Visit (windows span)
variable {δ C₀ : ℝ}

open Peak.Curvature (tendsto_atStep)
variable {M : ℝ}

variable (s₀ : Scene hν hS hp)

set_option maxHeartbeats 1200000 in
theorem constants :
    ∃ E : Scheme ν, ∀ {r : Rates} {δ C₀ : ℝ}, s₀.Room r δ C₀ → δ ≤ 1 → s₀.Deep fun z =>
      let M := s₀.depth z.L z.R z.j
      Room (s₀.frame r z.L z.R z.j) (s₀.window r z.L z.R z.j) E M s₀.initial.g.c (s₀.size z) z.ν ∧
        0 ≤ M := by
  obtain ⟨J,hJ,η,hη,N,hN⟩ := s₀.coefficients loss_pos
  obtain ⟨E,hE,hD⟩ := Seam.choose hν s₀.initial.g.cost_pos.le hJ
  refine ⟨E,?_⟩
  intro r δ C₀ hr hd
  obtain ⟨η',hη',N',hN'⟩ := ground s₀ hr
  have hv := hr.outer.2.trans (mul_le_of_le_one_left hr.exponent.1.le hd)
  have hu := hr.inner.2.trans ((mul_le_of_le_one_left hr.outer.1.le hd).trans hv)
  apply s₀.deep
  intro z hz ht hm
  apply Scene.in_ultra
  intro u hul
  obtain ⟨hl,hl',ho⟩ := Source.Cloud.holes hz ht hul hr.inner.1 hu r.b₄ r.b_f r.C
  have hi := Source.Cloud.smooth_radius hz ht hul
    (by linarith only [hr.width,s₀.initial.g.small] : 16*r.b ≤ 1)
    ν s₀.vectors s₀.initial.X r.b₂ r.b₄ r.b_f r.C
  have hj := hl'.const_mul (2*E.data.P.U)
  rw [mul_zero] at hj
  have h₀ := (tendsto_atStep hz ht).mono_left hul
  have h₁ := ht.mono_left hul
  have h₂ := hm.mono_left hul
  filter_upwards [h₁.eventually_ge_atTop N,h₁.eventually_ge_atTop N',h₂.eventually_le_const hη,
    h₂.eventually_le_const hη',h₂.eventually_le_const loss_pos,h₂.eventually_le_const
    (half_pos E.data.exponent.1),hi.eventually (eventually_ge_atTop (threshold E)),
    hj.eventually_le_const one_pos,hl'.eventually_le_const (by norm_num : (0:ℝ)<1/8),
    hl.eventually_le_const (open_mem E).1,ho,h₀.eventually_ge_atTop 0]
    with i ha hb hc hd' hq hp' hf hj' hs hw h₃ h₄
  have hv' := Scene.valid (s := s₀) (hz i)
  have hg := hN' (z i) hv' hb hd'
  let w := s₀.window r (z i).L (z i).R (z i).j
  have hh : 2*E.data.P.U*w.v ≤ 1 := hj'
  have hx : w.v ≤ 1/8 := hs
  have hm' : 0 < w.v := exp_pos _
  refine ⟨⟨?_,⟨J,hJ,?_,hN (z i) hv' ha hc r⟩,hq,hp',hf,?_,?_,hw,h₃⟩,h₄⟩
  · rw [hE]; exact hg
  · rw [hE,hD]
    rfl
  · change 2*E.data.P.U*w.v^2 ≤ w.v
    rw [sq,← mul_assoc]
    exact mul_le_of_le_one_left hm'.le hh
  change 8*w.v ≤ 1
  linarith only [hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
