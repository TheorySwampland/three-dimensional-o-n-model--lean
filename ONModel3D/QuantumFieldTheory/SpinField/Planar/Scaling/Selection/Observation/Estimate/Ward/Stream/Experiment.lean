module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Terminal

/-! # Physical test fields at the actual integer mesh -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}
open QFTInfra.Foundation
open Detector (point)
open Discrete (diff)
open Discrete.Common
open Construction.Response
open scoped Topology ContDiff

variable {F : Difference.Tensor}

open Discrete.Cover.Interpolation (point_sub point_norm)

variable {w : ℝ}

open Source.Local.Report.External (Region)
open Discrete.Cover (horizon)
open Discrete.Cover.Interpolation (charge charge_pos padding horizon_large word_room
  word_regular pair_regular)

variable {N : ℕ} {u : ℝ} {b : Spacing}

def cost (n : ℕ) := Classical.choose Cubic.bound * charge n

theorem cost_pos (n : ℕ) : 0 < cost n :=
  mul_pos (Classical.choose_spec Cubic.bound).1 (charge_pos _)

structure Experiment (N m M : ℕ) (w u : ℝ) (x : Fin n → Site) (A : Stokes.Potential) :
    Prop where
  region : Region A (point (mesh N) ∘ x) (point (mesh N) ∘ x) N w (active M m x)
  bound : ∀ i j k, k ≤ 4 → ∀ p, ‖iteratedFDeriv ℝ k (A i j) p‖ ≤ cost n * u ^ (-13:ℝ)
  outer : ∀ i j p, (mesh N).val * M ≤ ‖p‖ → A i j p = 0
  marked : ∀ i, ‖point (mesh N) (x i)‖ ≤ (mesh N).val * M
  apart : ∀ i j, i ≠ j → (m:ℝ) ≤ ‖x i-x j‖

theorem experiment (s : Sizes a u h m) (p : Layout m H (horizon a u) x)
    (hh : 32*m ≤ H) (hw : 128*w ≤ (mesh N).val*m) (hw₀ : 0 ≤ w) (hb : (mesh N).val ≤ 1)
    (ha : ∀ i, Affine (mesh N) (H/2) (x i) F)
    (hf : ∀ i j, Cubic.Regular (mesh N) (charge n * u ^ (-13:ℝ)) 4
      (physical (mesh N) F i j) ∧
      ∀ y ∉ box (3*horizon a u/4), physical (mesh N) F i j y = 0) :
    Experiment N m (horizon a u) w u x (extend (mesh N) (horizon a u) F) := by
  have hM := horizon_large s
  have ho : Padded (mesh N) (horizon a u) F := fun i j => (hf i j).2
  refine ⟨region p hh hw hw₀ ha ho,?_,ho.zero hM,marked_norm _ p,marked_apart p⟩
  intro i j k hk z
  rw [cost,mul_assoc]
  exact (Classical.choose_spec Cubic.bound).2 hb (by omega) (padding hM (ho i j))
    (hf i j).1 k hk z

theorem main_experiment (s : Sizes a u h m)
    (p : Layout m (wordRadius a h) (horizon a u) x)
    (hr : 3*r ≤ m) (hl : u^3/4 < a.val*r)
    (hab : a.val ≤ (mesh N).val) (hba : (mesh N).val ≤ 2*a.val)
    (hb : (mesh N).val ≤ 1) (hw : 128*w ≤ (mesh N).val*m) (hw₀ : 0 ≤ w) :
    Experiment N m (horizon a u) w u x (main a (mesh N) h (horizon a u) r x) := by
  refine experiment s p (word_room s) hw hw₀ hb ?_ (word_regular s p hr hl hab hba)
  exact fun i => (word_affine (mesh N) p i).soft (by have := p.room; omega) hr

theorem reference_experiment {x : Fin 2 → Site} (s : Sizes a u h m)
    (p : Layout m (pairRadius a h x) (horizon a u) x)
    (hh : 32*m ≤ pairRadius a h x)
    (hr : 3*r ≤ m) (hl : u^3/4 < a.val*r)
    (hab : a.val ≤ (mesh N).val) (hba : (mesh N).val ≤ 2*a.val)
    (hb : (mesh N).val ≤ 1) (hw : 128*w ≤ (mesh N).val*m) (hw₀ : 0 ≤ w) :
    Experiment N m (horizon a u) w u x (reference a (mesh N) h (horizon a u) r x) := by
  refine experiment s p hh hw hw₀ hb ?_ (pair_regular s p s.outer hr hl hab hba)
  have hS := pair_scaled a (mesh N) (wordRadius a h) (pairRadius a h x) x
  exact fun i => (hS.affine (pair_affine p s.outer i)).soft (by omega) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
