module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Tight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Interior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the actual differentiated moment estimate on the double
patch. The compact comparison uses no moment beyond order six. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point)

variable {t s u h K A B : ℝ} {x y : Point 2}

open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open scoped Topology

variable {F : Frame} {w : Window} {n ε b C : ℝ}
open Final.Raw (reading)
variable {D U R E a : ℝ}

open Final (Scene Rates series)
open Compare (Uniform Deep CompactSensor)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {scene : Scene hν hS hp} {O : Set (FieldLaw 2)} {r : Rates}

theorem stable (h : Final.Raw.Tight scene) : Uniform scene (Stable scene) := by
  obtain ⟨δ,hδ,C₀,h₀,O,ho,hf,h⟩ := h
  refine ⟨δ,hδ,C₀,h₀,O,ho,hf,?_⟩
  intro r hr K hK A ha
  obtain ⟨C,hC,N,ξ,hξ,hp⟩ := h r hr K hK
  refine ⟨C,hC,max N scene.threshold,ξ,hξ,?_⟩
  intro z hz hv hn hw t ht σ hσ
  have hy := Final.Scene.interior hz ((le_max_right ..).trans hn)
  refine ⟨⟨hν,?_,hy.2.2,?_⟩,?_⟩
  · unfold Final.Scene.frame Final.Scene.window Lattice.Window.shrink
    dsimp only
    positivity
  · exact exp_pos _
  intro t' s' u' h' x e hh P B
  have hd : h' ∈ Ioc (0:ℝ) (min (2*A) (1/100)) :=
    ⟨hh.1,le_min (by linarith only [hh.1,hh.2.trans (min_le_left ..)]) (hh.2.trans (min_le_right ..))⟩
  exact hp z hz hv ((le_max_left ..).trans hn) hw (P := P) (B := B) (e.patch ha hd) rfl
    ⟨hK,e.time,e.curve,e.location.2⟩

theorem compact_sensor (h : Final.Raw.Tight scene) : Uniform scene (CompactSensor scene) :=
  sensor (stable h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
