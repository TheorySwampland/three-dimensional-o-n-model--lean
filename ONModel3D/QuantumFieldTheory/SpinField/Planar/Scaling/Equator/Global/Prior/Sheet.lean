module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Grid
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Linarith

/-! # Bounded information of one block after reading part of several sheets

Cover the block by a bounded number of smaller cubes and read them one
after another. The cubes already read are added to the sparse record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open MeasureTheory Finset StatisticalMechanics
open UniqueCFT.Entropy (cmi_chain cmi_symm)
open Plane (sample)
open Window.Bridge (in_cube)
open Window.Ramp.Shell (Origin)
open Window.Ramp.Budget.Geometry (ends rectangle)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

private theorem cube_within {o c : Site} {s m : ℕ} (h : c ∈ move o (box s)) :
    move c (box m) ⊆ move o (box (s+m)) := by
  intro x hx
  rw [in_cube] at h hx ⊢
  push_cast
  linarith [dist_triangle x c o]

private def crop (e f : Site × Site) : Site × Site :=
  (fun i => max (e.1 i) (f.1 i),fun i => min (e.2 i) (f.2 i))

private theorem crop_eq (e f : Site × Site) : rect (crop e f) = rect e ∩ rect f := by
  ext x
  simp only [mem_inter,mem_rect,crop,max_le_iff,le_min_iff]
  exact ⟨fun h => ⟨fun i => ⟨(h i).1.1,(h i).2.1⟩,fun i => ⟨(h i).1.2,(h i).2.2⟩⟩,
    fun h i => ⟨⟨(h.1 i).1,(h.2 i).1⟩,(h.1 i).2,(h.2 i).2⟩⟩

private theorem record_thin {k : ℕ} {b : ℝ} {J : Finset Site} (hJ : Covered k b J)
    (I : Finset Site) (hI : I.card ≤ 2197) (R m : ℕ) (a : Site) :
    Thin ((J ∪ I.biUnion fun c => move c (box R)) ∩ move a (box m))
      (40000 * (|b|+1) * k + 450 * 2197) := by
  classical
  let E := I.image fun c => crop (ends c R) (ends a m)
  have he : (I.biUnion fun c => move c (box R)) ∩ move a (box m) = E.biUnion rect := by
    unfold E
    rw [image_biUnion,biUnion_inter]
    refine biUnion_congr rfl fun c _ => ?_
    rw [crop_eq,rectangle,rectangle]
  rw [union_inter_distrib_right,he]
  refine ((hJ.mono inter_subset_left).thin.union (Thin.rectangles E)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact_mod_cast card_image_le.trans hI

/-- The bound (I2) for one block in the free cube. -/
theorem bound : Block := by
  classical
  intro k b
  obtain ⟨o',_⟩ := Origin.choose NonGaussian.Threshold.free_at_chi zero_lt_one 1 2
  obtain ⟨C₁,r₀,hC₁,h₁⟩ := single o' (40000 * (|b|+1) * k + 450 * 2197) (by positivity)
  obtain ⟨C₂,hC₂,h₂⟩ := small (3*r₀+3)
  refine ⟨max (2197*C₁) C₂,hC₂.trans (le_max_right _ _),?_⟩
  intro n s o hs hn J P T hj hJ hP hT hd hPJ _
  rcases le_or_gt s (3*r₀+3) with h|h
  · exact (h₂ hs h hn hj hP hT hd hPJ).trans (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  let R := s/3
  have hR : 0 < R := by unfold R; omega
  have hr : r₀ ≤ R := by unfold R; omega
  have h3 : 3*R ≤ s := by unfold R; omega
  obtain ⟨I,hI,hIs,hc⟩ := cube_grid (R := R) (s := s) hR (by unfold R; omega) o
  let K := fun c : Site => move c (box R)
  have hK (c) (hc : c ∈ I) (m : ℕ) (hm : m ≤ 7*s) : move c (box m) ⊆ box n :=
    (cube_within (hIs hc)).trans ((cube_mono (by omega)).trans hn)
  have hK' (c) (hc : c ∈ I) (m : ℕ) (hm : m ≤ s) : Disjoint T (move c (box m)) :=
    hd.mono_right ((cube_within (hIs hc)).trans (cube_mono (by omega)))
  have hf : ∀ E ⊆ I, UniqueCFT.Entropy.cmi (total n) T J (E.biUnion K) ≤ E.card * C₁ := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      simp [UniqueCFT.Entropy.cmi]
    | insert a E ha ih =>
      intro hE
      obtain ⟨haI,hEI⟩ := insert_subset_iff.mp hE
      have hEn : E.biUnion K ⊆ box n :=
        biUnion_subset.mpr fun c hc => hK c (hEI hc) R (by omega)
      have hJ' : J ∪ E.biUnion K ⊆ box n := union_subset hj hEn
      have he : UniqueCFT.Entropy.cmi (total n) T (J ∪ E.biUnion K) (K a) ≤ C₁ := by
        rw [cmi_symm,total_cmi hJ' (hK a haI R (by omega)) hT]
        exact h₁ hR hr (hK a haI _ (by omega)) hJ'
          (record_thin hJ E ((card_le_card hEI).trans hI) R _ a) (Subset.refl _) hT
          (hK' a haI _ (by omega))
      rw [biUnion_insert,union_comm,cmi_chain,card_insert_of_notMem ha]
      push_cast
      linarith [ih hEI]
  have hp : P ⊆ box n := hP.trans ((cube_mono (by omega)).trans hn)
  have hu : Disjoint (I.biUnion K) T :=
    (disjoint_biUnion_left I K T).mpr fun c hc => (hK' c hc R (by omega)).symm
  rw [← total_cmi hj hp hT]
  refine ((total_submodular n).cmi_mono (hP.trans hc) (Subset.refl T) hu).trans ?_
  rw [cmi_symm]
  exact (hf I (Subset.refl _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hC₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
