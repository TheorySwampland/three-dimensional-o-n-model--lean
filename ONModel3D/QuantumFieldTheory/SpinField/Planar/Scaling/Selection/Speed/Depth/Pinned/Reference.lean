module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Product
import Mathlib.Tactic.Linarith

/-! The surprise of a small piece of a wall. The reference law is the free
cube around the piece. The spins already known near the piece form
finitely many rectangles, which may touch it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open LayerBridge.Surface (InRegion)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {o : Site} {L : ℕ} {V U : Finset Site}

/-- The cube on which the surprise of a piece at o depends. -/
def scope (o : Site) (L : ℕ) : Finset Site := move o (box (5 * width L))

/-- Unknown spins near o. -/
def core (o : Site) (L : ℕ) (V : Finset Site) : Finset Site := V ∩ move o (box (4 * width L))

/-- Known spins near o. -/
def pins (o : Site) (L : ℕ) (V : Finset Site) : Finset Site := scope o L \ V

def surprise (o : Site) (L : ℕ) (V U : Finset Site) (σ : Ω) : ℝ :=
  max (gain (Block.law o (5 * width L)) (core o L V) (pins o L V) U σ) 0

theorem core_inside (o : Site) (L : ℕ) (V : Finset Site) : neighborhood (core o L V) ⊆ scope o L :=
  (Layer.Ramp.neighbors inter_subset_right).trans ((Scaling.Equator.Window.Ramp.neighbor_ball o (4 * width L)).trans
    (map_subset_map.mpr (Critical.Cut.box_subset (by unfold width; omega))))

theorem law_region (o : Site) (L : ℕ) : InRegion betaChi (scope o L) (Block.law o (5 * width L)) :=
  Scaling.Equator.Window.Ramp.Budget.Density.in_region _
    ((Scaling.Equator.Window.Ramp.neighbor_ball o (5 * width L)).trans
      (map_subset_map.mpr (Critical.Cut.box_subset (by unfold width; omega))))

theorem surprise_known (hV : U ⊆ core o L V) : DependsOn (surprise o L V U) (scope o L : Set Site) :=
  fun _ _ h => congrArg (max · 0) (gain_known (core_inside o L V) sdiff_subset hV h)

theorem continuous_surprise (o : Site) (L : ℕ) (V U : Finset Site) : Continuous (surprise o L V U) :=
  (continuous_gain _ _ _ _).max continuous_const

theorem surprise_mean (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ (o : Site) (V U : Finset Site),
      (∃ K : Finset (Site × Site), K.card ≤ 343 ∧ pins o L V = K.biUnion Layer.rect) →
      U ⊆ V → U ⊆ move o (box (3*L+1)) →
      (∫ σ, surprise o L V U σ ∂(Block.law o (5 * width L)).toMeasure) ≤ C := by
  obtain ⟨C,hC,h⟩ := information hν
  refine ⟨C+1,by positivity,?_⟩
  have hw : Tendsto width atTop atTop := tendsto_atTop_mono (fun L => show L ≤ width L by unfold width; omega) tendsto_id
  filter_upwards [hw.eventually h] with L hL o V U hK hU hU'
  have grow {a b : ℕ} (hab : a ≤ b) : move o (box a) ⊆ move o (box b) :=
    map_subset_map.mpr (Critical.Cut.box_subset hab)
  have hu : U ⊆ core o L V := subset_inter hU (hU'.trans (grow (by unfold width; omega)))
  have hd : Disjoint (pins o L V) (core o L V) := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hx).2 (mem_inter.mp hy).1
  refine (gain_mean (law_region o L) (core_inside o L V) sdiff_subset hd hu).trans (add_le_add ?_ le_rfl)
  have hf : ⌊(8:ℝ)/5*(2*width L : ℕ)⌋₊ ≤ 4 * width L := by
    refine Nat.floor_le_of_le ?_
    push_cast
    linarith only [(Nat.cast_nonneg (width L) : (0:ℝ) ≤ width L)]
  have hs : 4 * (5 * width L) = 20 * width L := by ring
  have h₁ := hL o (Stress.Fixed.exterior 0) U (scope o L \ (pins o L V ∪ core o L V)) (pins o L V)
    (hU'.trans (grow (by unfold width; omega)))
    (disjoint_left.mpr fun x hx hy => by
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      refine hn (mem_union.mpr ?_)
      by_cases hv : x ∈ V
      · exact .inr (mem_inter.mpr ⟨hv,grow hf hy⟩)
      · exact .inl (mem_sdiff.mpr ⟨hx,hv⟩))
    (sdiff_subset.trans (grow (by omega))) (sdiff_subset.trans (grow (by omega))) hK
  rw [Block.law,hs]
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
