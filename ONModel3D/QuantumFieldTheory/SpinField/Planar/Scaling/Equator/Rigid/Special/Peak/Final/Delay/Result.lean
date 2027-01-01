module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Scene
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Prove the full delay price from the two physical lattice comparisons. -/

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

theorem physical (s₀ : Scene hν hS hp) {β : ℝ} (hβ : 1 ≤ β)
    (hc : CentralAt s₀ β) (hs : ShellAt s₀ (shellOrder β)) :
    Seam.Delay s₀ := by
  obtain ⟨d,hd,C₀,hC₀,h⟩ :=
    Scene.uniform_and (prepared s₀) (Scene.uniform_and hc hs)
  refine ⟨d,hd,C₀,hC₀,fun r hr => ?_⟩
  filter_upwards [h r hr] with γ hh
  obtain ⟨⟨hγ,K,hK,H,hH,he⟩,⟨C,hC,h₁⟩,U,hU,h₃⟩ := hh
  have ho := order hβ hC
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and (ho.eventual U))
  have hp := range_late s₀ hr.annulus.1 hγ.1 T
  refine ⟨price T (bill K (C+1+2*H)) (rough K H (exp (-T))),le_max_left ..,
    (hp.and (he.and (h₁.and h₃))).mono ?_⟩
  rintro z _ ⟨⟨hm,hx⟩,hi,⟨ha,hb⟩,hc⟩
  exact scene_price hi ho (fun t ht => (hT t ht).2) (hT T le_rfl).1
    hγ hK hU hH hm hx ha hb hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
