module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Table
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A table on the smaller tiles, in units of the larger tile.
Each precision is multiplied by the ratio of box sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory StatisticalMechanics NonGaussian Critical
open scoped Classical
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.White (signal)
open Recovery.Layer.Band.Tree (child combine grouped)
open Block (width tile)

variable {H I : Type} {q L g : ℕ} {d K κ m δ : ℝ} {c : Site}
    (Y : Second H I q d 1 c L)

theorem Second.zone_subset (i : Site) (j : H) : Y.zone i j ⊆ Block.tile c L i :=
  (Y.inside i j).trans (Finset.filter_subset _ _)

theorem Second.cell_subset (i : Site) (j : I) : Y.cell i j ⊆ Block.tile c L i :=
  (Y.subset i j).trans (Y.zone_subset i _)

theorem Second.unit (i : Site) (j : I) : Y.factor i j = 1 :=
  le_antisymm (Y.bound i j).2 (Y.bound i j).1

def Second.group (g : ℕ) (hd : 0 ≤ d) (hk : κ ∈ Set.Icc 1 K) :
    Second (↥(box g) × H) (↥(box g) × I) q d K c (combine g L) where
  zone i a := Y.zone (child g i a.1) a.2
  label i a := childLabel a.1 (Y.label (child g i a.1) a.2)
  cell i j := Y.cell (child g i j.1) j.2
  parent i j := (j.1,Y.parent (child g i j.1) j.2)
  factor _ _ := κ
  inside i a := (Y.inside _ _).trans (child_room a.1 _)
  apart _ := child_apart Y.apart Y.zone_subset
  full _ x hx := by
    obtain ⟨b,hb⟩ := child_full hx
    obtain ⟨j,hj⟩ := Y.full _ x hb
    exact ⟨(b,j),hj⟩
  subset _ _ := Y.subset _ _
  disjoint _ := child_apart Y.disjoint Y.cell_subset
  cover _ a x hx := by
    obtain ⟨j,hj⟩ := Y.cover _ _ x hx
    exact ⟨(a.1,j),hj⟩
  small _ _ x hx z hz := (Y.small _ _ x hx z hz).trans
    (mul_le_mul_of_nonneg_left (child_width g L) hd)
  bound _ _ := hk

theorem Second.group_rows {X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z)
    (hd : 0 ≤ d) (hk : Z / X ∈ Set.Icc 1 K)
    {E : Type} (u : E → H → unitInterval) (m : ℝ) (g : ℕ) :
    (fun i σ (e : ↥(box g) → E) => (Y.group g hd hk).rows Z m i σ (fun j => u (e j.1) j.2)) =
      Draw.family g (fun i σ e => Y.rows X m i σ (u e)) := by
  funext i σ e j
  have he (w : ℝ) : Z / X * w / Z = 1 * w / X := by field_simp
  simp only [Second.rows,Second.group,signal,Draw.family,Y.unit,he]

theorem HeightTable.group {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype H] {P : Sensor A c L} {ν : Mesh.Grid.Law} (h : HeightTable ν H q d 1 m δ P)
    (hν : IsFreeBoundaryState betaChi ν) (g : ℕ) (hd : 0 ≤ d)
    (hk : boxSum ν (width (combine g L)) / boxSum ν (width L) ∈ Set.Icc 1 K) :
    HeightTable ν (↥(box g) × H) q d K m ((box g).card * δ) (grouped P g) := by
  obtain ⟨E,I,hE,hI,π,hπ,Y,u,hu,⟨T⟩⟩ := h
  refine ⟨↥(box g) → E,↥(box g) × I,inferInstance,inferInstance,Measure.pi fun _ => π,inferInstance,
    Y.group g hd hk,(fun e j => u (e j.1) j.2),child_height hu,?_⟩
  rw [Second.group_rows Y (Threshold.boxSum_pos hν _) (Threshold.boxSum_pos hν _) hd hk u m g]
  exact ⟨T.group g⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
