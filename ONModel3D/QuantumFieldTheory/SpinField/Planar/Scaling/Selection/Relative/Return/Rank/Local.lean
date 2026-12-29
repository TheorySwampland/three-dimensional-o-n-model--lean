module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Local.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Local.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Boundary
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
import Mathlib.Tactic.Linarith

/-! A bounded number of local information estimates pays for each
pair of adjacent complete walls in the genuine free collar. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Finset Filter MeasureTheory StatisticalMechanics
open NonGaussian
open Scaling.Equator.Window.Ramp (neighbor_ball)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open LayerBridge.Surface (InRegion)
open Stress.Fixed.Construction.Displacement.Report
open Stiffness.Walk (mem_ball)
open Recovery.Block.Compact.Cut (thick mem_thick neighborhood_thick)
local notation "collarLaw" => Recovery.Block.Compact.Cut.law
open Recovery.Block.Cover (grid grid_cover grid_card count)
open scoped Classical

private theorem wall_chain (η : ProbabilityMeasure (SpinConfiguration 2))
    (J P A Q : Finset Site) :
    Layer.cmi η J (P ∪ A) Q = Layer.cmi η J P Q + Layer.cmi η (J ∪ P) A Q := by
  simp only [Layer.cmi,union_assoc]
  ring

theorem wall_information {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ (o : Site) {R R' : ℕ},
      8*t ≤ R → R+8*t ≤ R' → R' ≤ 24*t →
      ∀ J : Finset Site, J ⊆ zone o t → RectCover J 6 →
      Layer.cmi (collarLaw (collar o t)) J (wall o R) (wall o R') ≤ C := by
  obtain ⟨C,hC,h⟩ := finite_box_information hν
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp h
  let N := count 22 64
  have hN : 0 < (N:ℝ) := by unfold N count; positivity
  refine ⟨(N:ℝ)*C,mul_pos hN hC,?_⟩
  filter_upwards [eventually_ge_atTop (32*(r₀+1))] with t ht o R R' hR hGap hR' J hJ hJrect
  let r := t/32
  have hr₁ : 1 ≤ r := by dsimp [r]; omega
  have hr : r₀ ≤ r := by dsimp [r]; omega
  have ht₁ : 1 ≤ t := by omega
  have hclose : 21*r ≤ 2*t := by dsimp [r]; omega
  have hNear : 3*r+2 ≤ 2*t := by dsimp [r]; omega
  have hWide : 3*r < 8*t := by dsimp [r]; omega
  have hratio : t ≤ 64*r := by dsimp [r]; omega
  let P := wall o R
  let Q := wall o R'
  let T := grid o r P
  let η := collarLaw (collar o t)
  let U := thick (zone o t) (3*r+1)
  have hPz : P ⊆ zone o t := wall_subset_zone hR (by omega)
  have hQz : Q ⊆ zone o t := wall_subset_zone (by omega) hR'
  have hZU : zone o t ⊆ U := by
    intro x hx
    exact mem_thick.mpr ⟨x,hx,by simp only [dist_self]; positivity⟩
  have hReg : InRegion betaChi U η :=
    (FreeExterior.finite (Subset.refl (collar o t)) (Stress.Fixed.exterior 0)).region
      (neighborhood_thick hNear)
  have hCard : T.card ≤ N :=
    grid_card (M := 22) (L := 64) (n := t)
      (fun x hx => mem_ball.mpr ((mem_zone.mp (hPz hx)).2.trans_eq (by norm_num))) hratio
  have hU (c : Site) (hc : c ∈ T) :
      FreeExterior η (move c (box (20*r))) ∧
      neighborhood (move c (box (2*r))) ⊆ U ∧ Disjoint (move c (box (2*r))) Q := by
    obtain ⟨x,hx,hdx⟩ := grid_witness hc
    have hx' := hPz hx
    have hD : move c (box (20*r)) ⊆ collar o t := by
      intro y hy
      have hy' := mem_ball.mp hy
      have hd := dist_triangle y c x
      have hcst : (21:ℝ)*r ≤ 2*t := by exact_mod_cast hclose
      push_cast at hy'
      refine mem_thick.mpr ⟨x,hx',?_⟩
      push_cast
      linarith
    refine ⟨FreeExterior.finite hD _,?_,?_⟩
    · intro y hy
      have hy' := mem_ball.mp (neighbor_ball c (2*r) hy)
      have hd := dist_triangle y c x
      refine mem_thick.mpr ⟨x,hx',?_⟩
      push_cast at hy' ⊢
      linarith
    · refine disjoint_left.mpr fun y hy hQy => ?_
      have hxR := mem_wall.mp hx
      have hyR := mem_wall.mp hQy
      have hy' := mem_ball.mp hy
      have h₁ := dist_triangle y c o
      have h₂ := dist_triangle c x o
      have hs : (3:ℝ)*r < 8*t := by exact_mod_cast hWide
      have hg : (R:ℝ)+8*t ≤ R' := by exact_mod_cast hGap
      push_cast at hy'
      linarith only [hs,hg,h₁,h₂,hxR,hyR,hy',hdx]
  have hsum (S : Finset Site) (hS : S ⊆ T) :
      Layer.cmi η J (P ∩ tileUnion S r) Q ≤ (S.card:ℝ)*C := by
    induction S using Finset.induction_on with
    | empty =>
      simp [tileUnion,Layer.cmi]
    | @insert c S hc ih =>
      have hcT := hS (mem_insert_self _ _)
      have hST := (subset_insert _ _).trans hS
      obtain ⟨he,hn,hd⟩ := hU c hcT
      have hLocal := hr₀ r hr c η U (J ∪ (P ∩ tileUnion S r)) (P ∩ move c (box r)) Q
        he hReg hn (union_subset (hJ.trans hZU) (inter_subset_left.trans (hPz.trans hZU)))
        inter_subset_right (hQz.trans hZU) hd (wall_prefix hcT S hST (by omega) hJrect)
      rw [tileUnion_insert,inter_union_distrib_left,wall_chain,card_insert_of_notMem hc,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add (ih hST) hLocal
  have hAll := hsum T Subset.rfl
  have hCoverage : P ⊆ tileUnion T r := grid_cover o r P
  rw [inter_eq_left.mpr hCoverage] at hAll
  exact hAll.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hC.le)

theorem local_information {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ o : Site,
      let η := collarLaw (collar o t)
      let J := planeRecord o t
      let U := wall o (8*t)
      let V := wall o (16*t)
      let W := wall o (24*t)
      Layer.cmi η J U V + Layer.cmi η J V W ≤ C := by
  obtain ⟨C,hC,h⟩ := wall_information hν
  refine ⟨C+C,add_pos hC hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t h ht o
  have hJ := planeRecord_rectangles o ht
  exact add_le_add
    (h o (R := 8*t) (R' := 16*t) (by omega) (by omega) (by omega) _ (planeRecord_subset o t) hJ)
    (h o (R := 16*t) (R' := 24*t) (by omega) (by omega) (by omega) _ (planeRecord_subset o t) hJ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
