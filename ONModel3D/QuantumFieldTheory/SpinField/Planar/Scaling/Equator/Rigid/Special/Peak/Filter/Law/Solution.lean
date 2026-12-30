module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Real
import Mathlib.Tactic.Linarith

/-! The single low scalar target is a bounded real sum. Matching its
projection through degree three removes the entire vector through degree four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation)
open UniqueCFT.Geometry.Pulse (plane)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open Equator.Peak.Wall.Width (output output_injective)
open WallFilter.Action (Acts Moves)
open Cone (Rate)
open Filter Set
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {M : Translation H} {x y z w : H} {a d e t : ℝ}
local notation "T" => unitRadial J l p

variable {L : Ladder (layer (unitRadial J l p))} {i j : Fin 3}

section Projection

variable {K : H →L[ℂ] H} (hs : Levels K)

open scoped Classical in
def low : H →L[ℂ] H := ∑ d ∈ (hs.finite 3).toFinset, part K d

theorem low_mem (x : H) : low hs x ∈ sublevel K 3 := by
  classical
  rw [low,sum_apply]
  exact Submodule.sum_mem _ fun d hd =>
    layer_le_sublevel ((hs.finite 3).mem_toFinset.mp hd).1 (part_mem K d x)

theorem low_self (hx : x ∈ sublevel K 3) : low hs x = x := by
  classical
  rw [low,sum_apply]
  exact (hs.sublevel_sum hx).symm

theorem low_part (hd : d ≤ 3) (x : H) : part K d (low hs x) = part K d x := by
  classical
  rw [low,sum_apply,map_sum]
  by_cases h : layer K d = ⊥
  · have he (x : H) : part K d x = 0 := by
      have hm := part_mem K d x
      rw [h] at hm
      exact hm
    simp only [he,Finset.sum_const_zero]
  rw [Finset.sum_eq_single_of_mem d ((hs.finite 3).mem_toFinset.mpr ⟨hd,h⟩)
    (fun e _ he => part_other hs.symmetric (part_mem K e x) he.symm),part_self (part_mem K d x)]

end Projection

variable {Θ : Conjugation H} {v : Fin 3 → H}

open scoped Classical in
theorem solution (hr : Reflects Θ J l p) (hh : Heats J l p) (hs : Levels T)
    (h : Acts M J l p L) (ha : 0 < a) (hv : Θ.act (v 2) = v 2)
    (hz : ∀ i, ∀ d ≤ 2, part T d (v i) = 0)
    (hc : ∀ d, L.Closed d (fun i => part T d (v i))) :
    ∃ z ∈ sublevel T 3, Θ.act z = z ∧
      ‖z‖ ≤ ((hs.finite 4).toFinset.card:ℝ) * (a * ‖v 2‖) ∧
      ∀ i, ∀ d ≤ 4, part T d (v i) = a⁻¹ • L.P (d-1) i (part T (d-1) z) := by
  choose z hm hr' hb he using (fun d => solve hr hh hs h hv hz d (hc d))
  let S := (hs.finite 4).toFinset
  let x := ∑ d ∈ S, a • z d
  have hx : x ∈ sublevel T 3 := by
    refine Submodule.sum_mem _ fun d hd =>
      (sublevel T _).smul_of_tower_mem _ (layer_le_sublevel ?_ (hm d))
    linarith only [((hs.finite 4).mem_toFinset.mp hd).1]
  refine ⟨x,hx,?_,?_,fun i d hd => ?_⟩
  · unfold x
    simp only [map_sum,← Complex.coe_smul a,map_smulₛₗ,Complex.conj_ofReal,hr']
  · refine (norm_sum_le S _).trans ((Finset.sum_le_sum (g := fun _ => a*‖v 2‖) ?_).trans_eq ?_)
    · intro d _
      rw [norm_smul,Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left (hb d) ha.le
    rw [Finset.sum_const,nsmul_eq_mul]
  have hpart (e : ℝ) (hne : e ≠ d) : part T (d-1) (a • z e) = 0 := by
    rw [ContinuousLinearMap.map_smul_of_tower,part_other hs.symmetric (hm e)
      (by intro he'; apply hne; linarith),smul_zero]
  unfold x
  rw [map_sum]
  by_cases hd' : d ∈ S
  · rw [Finset.sum_eq_single_of_mem d hd' (fun e _ hn => hpart e hn),
      ContinuousLinearMap.map_smul_of_tower,part_self (hm d),ContinuousLinearMap.map_smul_of_tower,
      inv_smul_smul₀ ha.ne',he d i]
  rw [Finset.sum_eq_zero (fun e h => hpart e (by rintro rfl; contradiction)),map_zero,smul_zero]
  by_contra hn
  exact hd' ((hs.finite 4).mem_toFinset.mpr
    ⟨hd,(Submodule.ne_bot_iff _).mpr ⟨_,part_mem T d (v i),hn⟩⟩)

theorem residual (hs : Levels T) (L : Ladder (layer T)) {x : H} {y : Fin 3 → H}
    (hz : low hs x = z)
    (hv : ∀ i, ∀ d ≤ 4, part T d (v i) = a⁻¹ • L.P (d-1) i (part T (d-1) z))
    (hy : ∀ i d, part T d (y i) = a⁻¹ • L.P (d-1) i (part T (d-1) x)) :
    ∀ i, ∀ d ≤ 4, part T d (v i-y i) = 0 := by
  intro i d hd
  rw [map_sub,hv _ _ hd,hy,← hz,low_part hs (by linarith),sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law
end
