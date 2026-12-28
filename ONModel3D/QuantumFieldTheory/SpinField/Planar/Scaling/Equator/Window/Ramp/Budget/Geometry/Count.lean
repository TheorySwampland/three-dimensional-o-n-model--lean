module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Frame
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Cell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith

/-! A volume count for every candidate block, followed by the
rectangular description of the actual retained record. The count also
covers blocks sampled only for the magnetic comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset StatisticalMechanics
open NonGaussian.Encounter (cube cube_card)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {c : Site} {J U D B : Finset Site} {R r k w : ℕ}

theorem core_cover (g : Gap c R D) (J : Finset Site) (w : ℕ) :
    core g J w ⊆ move c (box (2*R)) := by
  refine (filter_subset _ _).trans (Subset.trans ?_ (Bridge.band_cover g))
  exact sdiff_subset_sdiff (ball_mono (sub_le_self _ (by linarith [g.width_pos])))
    (ball_mono (le_add_of_nonneg_right (by linarith [g.width_pos])))

/-- Packing by full large blocks rather than by their representatives. -/
theorem pack (hr : 0 < r) (hk : 0 < k) (hs : r*k ≤ R)
    (hu : U ⊆ move c (box (2*R))) :
    (blocks r k U).card * (r*k)^3 ≤ 343 * R^3 := by
  let F := fun z => cube (corner (r*k) z) (r*k)
  have ha := Nat.mul_pos hr hk
  have hd : ((blocks r k U) : Set Site).PairwiseDisjoint F := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj => h (((cell_iff ha).mpr hi).symm.trans
      ((cell_iff ha).mpr hj))
  have hc : (blocks r k U).biUnion F ⊆ move c (box (3*R)) := by
    intro y hy
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hy
    obtain ⟨x,hx,he⟩ := mem_image.mp hi
    have hz := cell_dist ha (((cell_iff ha).mpr hi').trans he.symm)
    rw [Bridge.in_cube]
    refine (dist_triangle _ x _).trans ((add_le_add hz (Bridge.in_cube.mp (hu hx))).trans ?_)
    exact_mod_cast (show r * k + 2 * R ≤ 3 * R by omega)
  have h := card_le_card hc
  rw [card_biUnion hd,move,card_map,PhaseDiagram.Pressure.box_card] at h
  simp only [F,cube_card,sum_const,nsmul_eq_mul] at h
  exact h.trans ((Nat.pow_le_pow_left (by omega : 2*(3*R)+1 ≤ 7*R) 3).trans_eq
    (by rw [mul_pow]; rfl))

def ends (z : Site) (r : ℕ) : Site × Site :=
  (fun i => z i - r,fun i => z i + r)

theorem rectangle (z : Site) (r : ℕ) : rect (ends z r) = move z (box r) := by
  ext x
  have h : x ∈ move z (box r) ↔ x-z ∈ box r := by
    simpa using (mem_move (Λ := box r) z (x-z))
  rw [h,mem_rect,PhaseDiagram.Pressure.box_mem_iff]
  simp only [ends,Pi.sub_apply]
  exact forall_congr' fun _ => by omega

theorem rectangles (T : Finset (Site × Site)) (r : ℕ) (V : Finset Site)
    (ω : Sample k B) :
    ∃ S : Finset (Site × Site),
      T.biUnion rect ∪ observed r V ω = S.biUnion rect ∧ S.card ≤ T.card + B.card := by
  refine ⟨T ∪ (kept r V ω).image (fun i => ends (location r ω i) r),?_,?_⟩
  · simp only [union_biUnion,image_biUnion,rectangle,observed]
  · refine (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans ((card_le_univ _).trans ?_)) _)
    rw [Fintype.card_coe]

theorem block_count (hr : 0 < r) (hk : 0 < k) (hs : r*k ≤ R)
    (hu : U ⊆ move c (box (2*R))) :
    ((blocks r k U).card : ℝ) ≤ 343 * ((R:ℝ) / r / k)^3 := by
  rw [div_div,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast pack hr hk hs hu

theorem count {m : ℕ} {N : ℝ} (hr : 0 < r) (hk : 0 < k) (hs : r*k ≤ R)
    (hn : (R:ℝ) / r ≤ N) (hl : (m:ℝ) + 343 ≤ N)
    (hu : U ⊆ move c (box (2*R))) (T : Finset (Site × Site)) (ht : T.card ≤ m)
    (V : Finset Site) (ω : Sample k (blocks r k U)) :
    ∃ S : Finset (Site × Site),
      T.biUnion rect ∪ observed r V ω = S.biUnion rect ∧ (S.card : ℝ) ≤ N^4 := by
  obtain ⟨S,he,hb⟩ := rectangles T r V ω
  have h₁ : 1 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hx : (R:ℝ) / r / k ≤ N :=
    (div_le_self (by positivity) (by exact_mod_cast hk : 1 ≤ (k:ℝ))).trans hn
  refine ⟨S,he,?_⟩
  calc
    (S.card : ℝ) ≤ (m:ℝ) + (blocks r k U).card := by
      exact_mod_cast hb.trans (Nat.add_le_add_right ht _)
    _ ≤ (m:ℝ) * N^3 + 343 * N^3 :=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h₁))
        ((block_count hr hk hs hu).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 3) (by norm_num)))
    _ ≤ _ := by
      rw [← add_mul,pow_succ' N 3]
      exact mul_le_mul_of_nonneg_right hl (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
