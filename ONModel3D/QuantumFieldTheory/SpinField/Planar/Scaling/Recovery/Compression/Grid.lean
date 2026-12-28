module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Rows

/-! A partition of the annular observation can respect any prescribed
subset of coordinates. An extra bit on each spatial cell prevents its
projection from mixing the selected sites with the rest of the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed.Construction.Displacement.Report
open White (Index signal)
open Block (Partition)
local notation "Ω" => SpinConfiguration 2

/-- A block projection with separate colors and separate sides
of an arbitrary cut through the annulus. -/
structure Grid (r m : ℕ) (V : Set (Index r)) (H : ℝ) where
  blocks : Partition (Index r) (Fin m)
  color : Fin m → Fin 2
  colored : ∀ i, color (blocks.tag i) = i.2
  separate : ∀ i k, blocks.tag i = blocks.tag k → i ∈ V → k ∈ V
  bound : ∀ i j, blocks.matrix i j ^ 2 * (r:ℝ)^3 ≤ H

abbrev count (n : ℕ) := Fintype.card (Fin (White.rows n) × Bool)

variable {ν : ProbabilityMeasure Ω} {r : ℕ} {T a e : ℝ}

private def tag (n : ℕ) (V : Set (Index r)) (i : Index r) : Fin (count n) := by
  classical
  exact Fintype.equivFin _ (White.tag n i,decide (i ∈ V))

private def color (n : ℕ) (j : Fin (count n)) :=
  White.color n (((Fintype.equivFin (Fin (White.rows n) × Bool)).symm j).1)

private theorem colored (n : ℕ) (V : Set (Index r)) (i : Index r) :
    color n (tag n V i) = i.2 := by
  simp [tag,color,White.colored]

private theorem agree {n : ℕ} {V : Set (Index r)} {i k : Index r}
    (h : tag n V i = tag n V k) :
    White.tag n i = White.tag n k ∧ (i ∈ V ↔ k ∈ V) := by
  classical
  simpa only [tag,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,decide_eq_decide] using h

theorem residual (h : White.Rows ν) (hT : 0 < T) (he : 0 < e) :
    ∃ (m : ℕ) (H : ℝ), 0 < H ∧ ∀ᶠ r : ℕ in atTop,
      ∀ V : Set (Index r), ∃ G : Grid r m V H,
        Gaussian.residual ν.toMeasure (signal ν T r)
          (G.blocks.frame.project (signal ν T r)) ≤ e := by
  obtain ⟨D,hD,h'⟩ := h T hT
  obtain ⟨n,hn,hh⟩ := h' (e/1372) (by positivity)
  let H := (count n * D) / (e/2) + 1
  have hH : 0 < H := by unfold H; positivity
  have hm : count n * D ≤ H * (e/2) :=
    (div_le_iff₀ (half_pos he)).mp (le_add_of_nonneg_right zero_le_one)
  refine ⟨count n,H,hH,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with r hr hr' V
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
theorem fit (hp : White.Price ν) (hw : White.Weak ν) (hr : White.Rows ν)
    (hT : 0 < T) (he : 0 < e) :
    ∃ (m : ℕ) (H : ℝ), 0 < H ∧ ∀ᶠ r : ℕ in atTop,
      ∀ V : Set (Index r), ∃ G : Grid r m V H,
        Gaussian.Fit ν.toMeasure (signal ν T r) (G.blocks.frame.project (signal ν T r)) e := by
  obtain ⟨p,C,hp',hC,h⟩ := hp (2*T) (by positivity)
  obtain ⟨b,D,hb,hb',hD,h'⟩ := hw T hT
  obtain ⟨d,hd,hfit⟩ := Gaussian.fixed hp' hC hD hb hb' he
  obtain ⟨m,H,hH,hg⟩ := residual hr (mul_pos hb hT) hd
  refine ⟨m,H,hH,?_⟩
  filter_upwards [h,h',hg] with r hm hs hr' V
  obtain ⟨G,hG⟩ := hr' V
  have hh := hfit (μ := ν.toMeasure) G.blocks.frame (White.continuous_signal ν T r)
  have h₁ (a : ℝ) : Gaussian.dilate a (signal ν T r) = signal ν (a*T) r :=
    White.dilate ν T a r
  rw [h₁,h₁] at hh
  exact ⟨G,hh hm hs hG⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression
end
