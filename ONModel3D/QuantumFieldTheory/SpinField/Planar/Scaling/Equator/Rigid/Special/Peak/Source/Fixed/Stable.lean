module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Compare.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact family of prices suffices for the fixed-truncation
comparison. The admissible coarse width depends on the window,
the requested accuracy, and the compact curvature interval. -/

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

def Stable (scene : Scene hν hS hp) (O : Set (FieldLaw 2)) (r : Rates) (K : ℝ) :=
  ∀ A : ℝ, Side K (2*A) → ∃ D > (0:ℝ),
    Deep scene O r K (fun F w _ a _ _ => Ready F w ∧ Prices F w K A (D*a^2))

theorem sensor (h : Uniform scene (Stable scene)) :
    Uniform scene (CompactSensor scene) := by
  obtain ⟨δ,hδ,C₀,h₀,O,ho,hf,h⟩ := h
  refine ⟨δ,hδ,C₀,h₀,O,ho,hf,?_⟩
  intro r hr K hk
  refine Eventually.of_forall fun n => ?_
  obtain ⟨H⟩ := Motion.window_bound n
  obtain ⟨R,hR,hs⟩ := circle hk n
  have h₁ := hk.trans hR
  obtain ⟨A,ha,hd⟩ := side_double h₁
  obtain ⟨U,hu,hm⟩ := amplitudes n h₁ ha
  obtain ⟨V,hV,hv⟩ := probe_cost H ha hm h₁ hu
  obtain ⟨D,hD,N,ξ,hξ,hp⟩ := h r hr R h₁ A hd
  intro η hη
  have ht : Tendsto (fun b : ℝ => V*b^(7/8:ℝ)*D) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun b : ℝ => V*b^(7/8:ℝ)*D) := by fun_prop
    simpa [Real.zero_rpow (by norm_num : (7/8:ℝ) ≠ 0)] using
      (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hη),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds H.gap),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (lt_min ha.positive (by norm_num : (0:ℝ) < 1/100)))] with b hb hη' he hw
  refine ⟨N,ξ,hξ,?_⟩
  intro z hz hz' hn hv' t ht σ hσ ε hε y hy
  obtain ⟨e,hp'⟩ := hp z hz hz' hn hv' t ht 1
    ⟨inv_le_one_of_one_le₀ h₁,h₁⟩
  refine (hv e (hs _ hσ) ht hε ⟨hb,hw.le⟩ he.le hy (by positivity) hp').trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hη'.le (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
