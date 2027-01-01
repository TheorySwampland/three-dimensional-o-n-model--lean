module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Measured
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Interior observations of the actual primitive give
measurable response functions on the whole parameter plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Real Set Stress.Fixed
open Peak Peak.Curvature
open Equator.Quiet.Profile (Primitive)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable {s : Scene hν hS hp} {z : Sample} {r : Rates} {δ C₀ : ℝ}

def threshold (s : Scene hν hS hp) := max 0 (max s.initial.τ (s.initial.g.span/s.initial.g.c))

theorem interior (hz : s.Valid z) (hn : s.threshold ≤ z.depth) :
    0 ≤ s.depth z.L z.R z.j ∧
    0 ≤ s.size z ∧
    IsBoundedObservable (s.initial.X z.L z.R z.j) := by
  have h₀ : 0 ≤ z.depth := (le_max_left ..).trans hn
  have hl := (le_min_iff.mp (le_min_iff.mp h₀).2).1
  have hr := (le_min_iff.mp (le_min_iff.mp h₀).2).2.trans
    (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ z.j)) _)
  have hm : 0 ≤ s.depth z.L z.R z.j :=
    le_min (by positivity) (le_min hl hr)
  have hs := s.initial.g.rate
  have hb := (max_le_iff.mp (max_le_iff.mp hn).2)
  have hv := le_min_iff.mp (le_min_iff.mp hb.2).2
  have hi := s.initial.family.primitive z.L z.R (hb.1.trans (min_le_left ..))
    (fun t ht => (hz.2.2 t ht).2) z.j hv.1
    (hv.2.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ z.j)) _))
    _ (right_mem_Ioc.mpr hs)
  have ha := add_pos_of_nonneg_of_pos (Selection.Speed.exponential_nonneg hz.1.1.le
      s.signal.nonneg s.signal.bound z.j)
    (sigma_pos s.initial.A.β z.ν z.L z.R z.j)
  exact ⟨hm,ha.le,(hi.at_one hs.le hm).1.bounded⟩

theorem diff_measurable (hd : δ ≤ 1) (h : s.Room r δ C₀)
    (hz : s.Valid z) (hn : s.threshold ≤ z.depth) :
    Measurable (Function.uncurry (s.diff r z.L z.R z.j)) := by
  obtain ⟨hm,_,ha⟩ := interior hz hn
  have hh := h.annulus.2.trans (mul_le_of_le_one_left h.sensor.1.le hd)
  unfold diff
  refine Source.Lattice.raw_measurable hν ?_ ha ?_ hm h.annulus.1.le hh
  · unfold frame window Source.Lattice.Window.shrink
    dsimp only
    positivity
  unfold window Source.Lattice.Window.shrink
  exact exp_pos _

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
