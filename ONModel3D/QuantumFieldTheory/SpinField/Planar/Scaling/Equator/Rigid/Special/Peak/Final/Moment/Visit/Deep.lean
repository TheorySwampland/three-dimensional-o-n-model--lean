module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Scope
import Mathlib.Tactic.Linarith

/-! At each late sample one packet works for every admissible moving unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Peak Peak.Curvature
open Rigid.Special.WallFilter (Polar Reading)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {D d P : ℝ} {z : Sample}


open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)

variable {g : Primitive.Control} {M a q t B L C : ℝ}
    {F : Frame} {H : Shell F.ν D g}


variable {e : ℝ}

variable {H₀ : Shell ν D s.initial.g}

def Fixed (s : Scene hν hS hp) (r : Rates) {D : ℝ} (H : Shell ν D s.initial.g)
    (P C e A : ℝ) (z : Sample) : Prop :=
  let M := s.depth z.L z.R z.j
  let F := s.frame r z.L z.R z.j
  A ≤ M/2 ∧ ∀ B > (0:ℝ), |log B| ≤ r.b_f*M/100 →
    Widths (shifted r M B) s.initial.g H.μ e (r.b_f*M/100) (M/2) ∧
    Packet (Unit.frame F B) H (shifted r M B) (M/2) (Unit.total (s.size z) B P)
      z.ν P C (small r M B)

theorem physical (h : Setup r s.initial.g H₀.μ e) (hp' : 0 < P) :
    ∃ C ≥ (1:ℝ), ∀ A : ℝ, s.Deep (Fixed s r H₀ P C e A) := by
  obtain ⟨C,_,η,hη,N,hc⟩ := late_primary s r H₀ h.lower
    (by linarith only [h.slow,h.lower]) hp'
  refine ⟨bill H₀ C P,bill_one ..,fun A => ?_⟩
  apply s.deep
  intro y hy ht hv
  have hm := tendsto_atStep hy ht
  have hi := eventual_allowance (div_pos s.initial.g.rate
    (by norm_num : (0:ℝ) < 16)) hy ht hv
  have hu := tendsto_exp_atTop.comp
    ((hm.const_mul_atTop h.lower).atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [hm.eventually h.late,ht.eventually_ge_atTop N,
    hv.eventually_le_const hη,hv.eventually_le_const hp',hi,
    ht.eventually_ge_atTop s.initial.τ,hu.eventually_ge_atTop H₀.P.U,
    hm.eventually_ge_atTop (2*A)] with i hw hn hq hq' ha hr hs hk
  let z := y i
  unfold Fixed
  intro M F
  change 2*A ≤ M at hk
  refine ⟨by linarith only [hk],fun B hb hb' => ?_⟩
  have hL := hw B hb hb'
  have hp₀ := hc _ (Scene.valid (hy i)) hn hq
  have he : M ≤ F.t := (min_le_right ..).trans ((min_le_left ..).trans
    (sub_le_self _ (hy i).2.2.1))
  exact ⟨widths h hL,packet hp₀ h hL hp'
    (Late.sizes h hL he ha ⟨(hy i).1.1.le,hq'⟩ (hy i).2.1)
    (hole_eq s r z) (smooth_size h hL (hole_eq s r z) hs)
    (scope s (hy i) (hr.trans (min_le_left ..)) r)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
