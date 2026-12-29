module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Grid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Rows

/-! The number of projected coordinates and the entry bound are chosen
before the row and the subset of coordinates kept on that row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report
open White (Index signal)
open Planar.Recovery.Block.Compression (radius)
open Collision (State)
open Planar.Recovery.Block.Compression (radius_pos radius_grows)
open Planar.Recovery.Compression (Grid count tag color colored agree)
open Block (Partition)

variable {ν : ℕ → State} {a : ℕ → Spacing} {T e : ℝ} {K : ℕ}

theorem residual (ha : Vanishing a) (h : Rows ν a) (hK : 0 < K) (hT : 0 < T) (he : 0 < e) :
    ∃ (m : ℕ) (H : ℝ), 0 < H ∧ ∀ᶠ i : ℕ in atTop,
      let r := radius K (a i)
      ∀ V : Set (Index r), ∃ G : Grid r m V H,
        Gaussian.residual (ν i).toMeasure (signal (ν i) T r)
          (G.blocks.frame.project (signal (ν i) T r)) ≤ e := by
  obtain ⟨D,hD,h'⟩ := h K hK T hT
  obtain ⟨n,hn,hh⟩ := h' (e/1372) (by positivity)
  let H := (count n * D) / (e/2) + 1
  have hH : 0 < H := by unfold H; positivity
  have hm : count n * D ≤ H * (e/2) :=
    (div_le_iff₀ (half_pos he)).mp (le_add_of_nonneg_right zero_le_one)
  refine ⟨count n,H,hH,?_⟩
  have hg := (radius_grows hK).comp (Ratio.tendsto_atBot_of_vanishing ha)
  filter_upwards [hh,hg.eventually (eventually_gt_atTop 0)] with i hr hr' r V
  have hr' : 0 < r := hr'
  let P := Partition.choose (tag n V) ((r:ℝ)^3) H
  have hc (i : Index r) : color n (P.tag i) = i.2 := colored n V i
  have hv (i k : Index r) (h : P.tag i = P.tag k) : i ∈ V → k ∈ V := (agree h).2.mp
  refine ⟨⟨P,color n,hc,hv,Partition.small_entry _ (by positivity) hH⟩,?_⟩
  refine (P.residual_bound (White.continuous_signal _ _ _)
    (by positivity : 0 ≤ e/1372/(r:ℝ)^3) hr.1 ?_).trans ?_
  · intro i k hik
    exact hr.2 i k ((hc i).symm.trans ((congrArg (color n) hik).trans (hc k)))
      (White.near hn hr' (agree hik).1)
  · apply White.total_budget hr' he hD hH hm (White.index_card hr')
    simpa only [P,Fintype.card_fin] using Partition.missed
      (tag n V) (by positivity : 0 < (r:ℝ)^3) H

/-- The same number of blocks works for all subsets and all sufficiently
large radii. A subset may be chosen after the mesh has been fixed. -/
theorem fit (ha : Vanishing a) (hp : Price ν a) (hw : Weak ν a) (hr : Rows ν a)
    (hK : 0 < K) (hT : 0 < T) (he : 0 < e) :
    ∃ (m : ℕ) (H : ℝ), 0 < H ∧ ∀ᶠ i : ℕ in atTop,
      let r := radius K (a i)
      ∀ V : Set (Index r), ∃ G : Grid r m V H,
        Gaussian.Fit (ν i).toMeasure (signal (ν i) T r) (G.blocks.frame.project (signal (ν i) T r)) e := by
  obtain ⟨p,C,hp',hC,h⟩ := hp K hK (2*T) (by positivity)
  obtain ⟨b,D,hb,hb',hD,h'⟩ := hw K hK T hT
  obtain ⟨d,hd,hfit⟩ := Gaussian.fixed hp' hC hD hb hb' he
  obtain ⟨m,H,hH,hg⟩ := residual ha hr hK (mul_pos hb hT) hd
  refine ⟨m,H,hH,?_⟩
  filter_upwards [h,h',hg] with i hm hs hr' r V
  obtain ⟨G,hG⟩ := hr' V
  have hh := hfit (μ := (ν i).toMeasure) G.blocks.frame (White.continuous_signal (ν i) T r)
  have h₁ (t : ℝ) : Gaussian.dilate t (signal (ν i) T r) = signal (ν i) (t*T) r :=
    White.dilate (ν i) T t r
  rw [h₁,h₁] at hh
  exact ⟨G,hh hm hs hG⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression
end
