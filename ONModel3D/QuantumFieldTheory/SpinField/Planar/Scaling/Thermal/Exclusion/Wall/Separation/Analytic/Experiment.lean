module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Labels

/-! An actual moving pair and one fixed stress template for each
of the three polarizations. The two main sites are allowed to be
rounded independently. Every shell stress uses the same local map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology
open Delete.Exterior.Packing renaming sites → insertionSites
open Stress.Fixed renaming Observable → Probe

structure Experiment (ι : Type*) where
  N : ι → ℕ
  W : ι → Probe
  X : ι → Probe
  Y : ι → Probe
  T : Fin 3 → ι → Probe
  x : ℝ → ι → Site
  y : ι → Site
  origin : Point 2
  fixed : Point 2
  unit : ℝ

namespace Experiment

variable {ι : Type*} {l : Filter ι} {Z : Experiment ι}
    {r A B C : ℝ} {p d : ℕ} {s : Marks} {t : ℝ}

def centers (Z : Experiment ι) (s : Marks) (t : ℝ) (i : ι) :=
  positions s (Z.N i) (Z.x t i) (Z.y i) Z.origin Z.unit t

def letters (Z : Experiment ι) (s : Marks) (i : ι) :=
  probes s (Z.X i) (Z.Y i) (fun j => Z.T j i)

def read (Z : Experiment ι) (s : Marks) (t : ℝ) (i : ι) :=
  value (Z.W i) (Z.centers s t i) (Z.letters s i)

structure Fits (Z : Experiment ι) (l : Filter ι) (p d : ℕ) (A B C : ℝ) : Prop where
  grows : Tendsto Z.N l atTop
  positive : 0 < Z.unit
  small : Z.unit ≤ 1
  gap : 100*Z.unit ≤ dist Z.origin Z.fixed
  away : Away l Z.N Z.W Z.origin Z.fixed Z.unit
  moving : ∀ t : ℝ, Tendsto (fun i => scale (Z.N i) (Z.x t i)) l
    (𝓝 (travel Z.origin Z.unit t 0))
  still : Tendsto (fun i => scale (Z.N i) (Z.y i)) l (𝓝 Z.fixed)
  near : Widths l Z.N p A Z.X
  far : Widths l Z.N d B Z.Y
  stress : ∀ j, Widths l Z.N 3 C (Z.T j)

theorem Fits.positions (h : Z.Fits l p d A B C) (hs : Distinct s) (t : ℝ)
    (k : Fin (s.length+2)) :
    Tendsto (fun i => scale (Z.N i) (Z.centers s t i k)) l
      (𝓝 (location (order s hs) Z.origin Z.fixed Z.unit t k)) := by
  cases k using Fin.cases with
  | zero => exact h.moving t
  | succ k =>
    cases k using Fin.cases with
    | zero => exact h.still
    | succ k =>
      simp only [centers,Parallel.positions,join,Fin.cons_succ,location]
      exact scale_grid h.grows _

theorem Fits.samples (h : Z.Fits l p d A B C) :
    ∃ b > (0:ℝ), b ≤ 1 ∧ ∀ s, Distinct s → Within shell s →
      ∀ t ∈ Metric.ball (0:ℝ) b, ∀ᶠ i in l,
        Sample (Z.W i) s (C/(Z.unit/100)^3)
          (max (A/(Z.unit/100)^p) (B/(Z.unit/100)^d)) (Z.read s t i) := by
  obtain ⟨b,hb,hu,hg⟩ := travel_radius h.positive
  refine ⟨b,hb,hu,fun s hs hi t ht => ?_⟩
  obtain ⟨hr,hl⟩ := hg t ht
  exact sample_ordered (x := Z.centers s t)
    (T := fun k => Z.T (s.get k).2) h.grows h.positive h.small hr hi h.gap
    (hl Z.origin) (order s hs) h.away (h.positions hs t) h.near h.far
    (fun k => h.stress (s.get k).2)

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
