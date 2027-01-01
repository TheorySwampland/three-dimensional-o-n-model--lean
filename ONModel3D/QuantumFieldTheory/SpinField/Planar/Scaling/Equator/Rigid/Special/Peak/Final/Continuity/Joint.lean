module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Interior
import Mathlib.Tactic.Positivity

/-! Joint time and curvature continuity of the physical mixed response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Source.Lattice
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

variable {F : Frame} {w : Window} {M b_x b_h : ℝ}

theorem raw_joint (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hM : 0 ≤ M) (hx : 0 ≤ b_x)
    (hh : b_x ≤ b_h) (x : ℝ) : Exchange.Joint x (Source.Lattice.raw F w M b_x b_h) := by
  obtain ⟨hn,hd⟩ := gap_of_rate hM hx hh
  let K := Icc (0:ℝ) 1 ×ˢ Exchange.band x
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let f (p : K) (u : ℝ) := ∫ y, outer p.val.1 p.val.2 (b_x*M) y u *
    moment F w p.val.1 p.val.2 (exp (-M)) (exp (-(b_h*M))) y u
  have hc : Continuous (fun p : K × Icc (0:ℝ) 1 => f p.1 p.2) :=
    Continuity.spatial (continuous_subtypeVal.fst.comp continuous_fst)
      (continuous_subtypeVal.snd.comp continuous_fst) (continuous_subtypeVal.comp continuous_snd)
      (exp_pos (-x)) (fun p => p.1.property.2.1) (fun p => p.2.property.1)
      hν hρ hA hf hn (exp_pos _) hd (exp (-M))
  refine continuousOn_iff_continuous_domRestrict.mpr
    ((Continuity.integrate (μ := volume) (f := f) isCompact_Icc hc).congr fun p => ?_)
  change (∫ u in Icc (0:ℝ) 1, f p u) = Source.Lattice.raw F w M b_x b_h p.val.1 p.val.2
  rw [Source.Lattice.raw,Source.Lattice.probe,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

namespace Scene

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Sample} {r : Rates} {δ C₀ : ℝ}

theorem diff_joint (hd : δ ≤ 1) (h : s.Room r δ C₀)
    (hz : s.Valid z) (hn : s.threshold ≤ z.depth) (x : ℝ) :
    Exchange.Joint x (s.diff r z.L z.R z.j) := by
  obtain ⟨hm,_,ha⟩ := interior hz hn
  have hh := h.annulus.2.trans (mul_le_of_le_one_left h.sensor.1.le hd)
  unfold diff
  refine raw_joint (F := s.frame r z.L z.R z.j) (w := s.window r z.L z.R z.j) hν ?_ ha ?_ hm h.annulus.1.le hh x
  · unfold frame window Source.Lattice.Window.shrink
    dsimp only
    positivity
  unfold window Source.Lattice.Window.shrink
  exact exp_pos _

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
