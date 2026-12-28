module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Room

/-! # Rigid zones of the averaged word and reference velocities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

open Discrete.Cover (pairFlow_near)

variable {u : ℝ}

theorem plateau_average {v : Fin 3 → Site → ℝ} (p : Layout m H M x)
    (hv : Plateau a H x v) (hr : 3*r ≤ m) :
    Plateau a (H/2) x (fun j => triple r (v j)) := by
  intro k j y hy
  refine triple_eq hr fun z hz => hv k j _ ?_
  rw [show y+z-x k = y-x k+z by abel]
  exact box_le (by have := p.room; omega : H/2+1 + m ≤ H+1)
    (Construction.Displacement.add_mem hy hz)

theorem word_plateau (p : Layout m (wordRadius a h) M x) (hr : 3*r ≤ m) :
    Plateau a (wordRadius a h / 2) x (wordField a h r x) :=
  plateau_average p (fun _ j _ hy => flow_near a p hy j) hr

theorem pair_plateau {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) M x)
    (ho : 8 * wordRadius a h ≤ M) (hr : 3*r ≤ m) :
    Plateau a (pairRadius a h x / 2) x (pairField a h r x) :=
  plateau_average p (fun _ j _ hy => pairFlow_near a p ho (min_le_left ..)
    (min_le_right ..) hy j) hr

theorem word_far (p : Layout m (wordRadius a h) M x) (hr : 3*r ≤ m)
    (y : Site) (hy : y ∉ box (M-2)) (i : Fin 3) : wordField a h r x i y = 0 := by
  rw [wordField_eq]
  have hM : 3 ≤ M := by have := p.wide; have := p.outer; omega
  exact Finset.sum_eq_zero fun k _ => curl_zero _ hM
    (fun i j _ hz => potential_zero a p hr k i j hz) hy i

theorem pair_far {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) M x)
    (ho : 8 * wordRadius a h ≤ M) (hr : 3*r ≤ m)
    (y : Site) (hy : y ∉ box (M-2)) (i : Fin 3) : pairField a h r x i y = 0 := by
  rw [pairField_eq]
  have hM : 3 ≤ M := by have := p.wide; have := p.outer; omega
  exact curl_zero _ hM (fun i j _ hz => joint_zero p ho hr i j hz) hy i

theorem word_rigid (p : Layout m (wordRadius a h) M x)
    (hm : 8 ≤ m) (hH : 4*m+4 ≤ wordRadius a h)
    (hn : 0 < n) (hr : 3*r ≤ m) :
    Rigid a (wordWindow a m M p.pos hn h r) x (thicken (box M)) :=
  rigid_of_plateau (half_layout p hm hH) rfl (word_plateau p hr) (word_far p hr)

theorem pair_rigid {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) M x)
    (hm : 8 ≤ m) (hH : 4*m+4 ≤ pairRadius a h x) (ho : 8 * wordRadius a h ≤ M)
    (hr : 3*r ≤ m) : Rigid a (pairWindow a m M p.pos h r) x (thicken (box M)) :=
  rigid_of_plateau (half_layout p hm hH) rfl (pair_plateau p ho hr) (pair_far p ho hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
