module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.ExteriorPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use the actual aperture bounds and full kernel continuity on late scene visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

open Peak (Sample)
variable {s₀ : Scene hν hS hp} {r : Rates} {z : Sample} {γ δ C₀ : ℝ}

def Reading (s₀ : Scene hν hS hp) (r : Rates) (γ K H : ℝ) (z : Sample) :=
  let F := s₀.frame r z.L z.R z.j
  let w := s₀.window r z.L z.R z.j
  let M := s₀.depth z.L z.R z.j
  let n := r.b_x*M
  0 ≤ M ∧ 0 ≤ s₀.size z ∧ s₀.size z ≤ s₀.R.K+2 ∧
  (∀ σ ≥ (0:ℝ), Joint F w σ) ∧
  ∀ σ ∈ Icc (exp (-(2*(γ*M)))) (exp (2*(γ*M))),
    Small F w n σ (K*s₀.size z) ∧ Large F w n σ (H*s₀.size z)

theorem joint (hz : s₀.Valid z) (hd : s₀.threshold ≤ z.depth) (hσ : 0 ≤ σ) :
    Joint (s₀.frame r z.L z.R z.j) (s₀.window r z.L z.R z.j) σ := by
  refine Scalar.continuous_fixed (F := s₀.frame r z.L z.R z.j)
    hν ?_ (Scene.interior hz hd).2.2 (exp_pos _) hσ
  exact pow_pos (exp_pos _) _

def Prepared (s₀ : Scene hν hS hp) (r : Rates) (γ : ℝ) :=
  γ ∈ Ioc (0:ℝ) (r.b_x/10000) ∧ ∃ K ≥ (1:ℝ), ∃ H ≥ (1:ℝ),
    s₀.Late (Reading s₀ r γ K H)

theorem prepared (s₀ : Scene hν hS hp) : s₀.Uniform (Prepared s₀) := by
  obtain ⟨δ,hδ,C,hC,hs⟩ := Seam.inner s₀
  obtain ⟨d,hd,A,hA,hL⟩ := Seam.wide s₀
  refine ⟨min δ d,⟨lt_min hδ.1 hd.1,(min_le_left ..).trans hδ.2⟩,max C A,
    hC.trans (le_max_left ..),fun r hr => ?_⟩
  obtain ⟨H,hH,hu⟩ := hL r (Scene.relax hr (min_le_right ..) (le_max_right ..))
  have hp := div_pos hr.annulus.1 (by norm_num : (0:ℝ) < 10000)
  filter_upwards [Ioc_mem_nhdsGT hp,hs r (Scene.relax hr (min_le_left ..) (le_max_left ..))]
    with γ hγ h
  obtain ⟨K,hK,hk⟩ := h
  refine ⟨hγ,K,hK,H,hH,((Scene.Late.depth s₀ s₀.threshold).and (hk.and hu)).mono ?_⟩
  rintro z hz ⟨hd,h₁,h₂⟩
  obtain ⟨hm,ha,_⟩ := Scene.interior hz hd
  refine ⟨hm,ha,Seam.measured hz hm,fun _ => joint hz hd,fun σ hσ => ⟨h₁ σ hσ,?_⟩⟩
  intro x hx v hv
  exact h₂ σ ((exp_pos _).trans_le hσ.1) x hx v (by simpa only [mul_assoc] using hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
