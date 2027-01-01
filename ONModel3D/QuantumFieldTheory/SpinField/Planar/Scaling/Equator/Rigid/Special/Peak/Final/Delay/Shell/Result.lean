module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Shell.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Shell.Rebase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Screen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The shell estimate on a neighborhood fixed for the requested
power, with an absolute exponent in the curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window quadratic_lower scalePrice)
open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Source (quadratic quadratic_nonneg)
open scoped Topology

variable {x y : Point 2} {F : Frame} {w : Window} {n : ℕ}
    {σ L m M a b v d q l K H C R B : ℝ}

open Seam (Scheme Receiver Room resize rebase)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {δ C₀ γ : ℝ}

set_option maxHeartbeats 1000000 in
theorem result (h : Central.Well s (n+10)) : ShellAt s n := by
  obtain ⟨E,hE⟩ := Seam.constants s
  obtain ⟨δ,hδ,C₀,hC₀,hg⟩ := h.wide (floor_pos E.gain.1)
  refine ⟨min δ (1/64),⟨lt_min hδ.1 (by norm_num),(min_le_left ..).trans hδ.2⟩,
    C₀,hC₀,fun r hr => ?_⟩
  filter_upwards [hg r (Scene.relax hr (min_le_left ..) le_rfl)] with γ hg
  obtain ⟨C,hC,R,hR,hg⟩ := hg
  have hh := Seam.late (hE hr ((min_le_left ..).trans hδ.2))
  have ht := Central.long s (1/r.b_x)
  refine ⟨cost E C R n,cost_ge ..,((hh.and ht).and hg).mono ?_⟩
  intro z _ hz M σ hσ L hL h₀ x hx v hv
  let F := s.frame r z.L z.R z.j
  let w := s.window r z.L z.R z.j
  have hσ' : σ ∈ Ioc (0:ℝ) 1 := ⟨(exp_pos _).trans_le hσ.1,hσ.2⟩
  have hm : 0 ≤ M := hz.1.1.2
  have hm' : 1 ≤ r.b_x*M := (div_le_iff₀' hr.annulus.1).mp hz.1.2
  obtain ⟨hh,hd,hu,hf,hl⟩ := geometry hr (min_le_right ..) hm hm' (w := w) rfl hσ'
    hL.2 hx.2 hv
  refine reprice hz.1.1.1 (by linarith only [hh,hm]) hd hu hf (zero_le_one.trans hC) hR
    hσ' hL.1 h₀ hx.1 hv ?_
  intro hρ hR' f hp hb
  have hu : |(rebase F v).t-z.j| ≤ M/4 := by
    change |((z.j:ℝ)+v)-z.j| ≤ _
    rwa [add_sub_cancel_left,abs_of_nonneg hv.1]
  exact hz.2 (rebase F v) rfl hu hρ (L/16) hR' 1 le_rfl hl E.B f hp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell
end
