module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Phase
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Decay
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Disintegrate
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Aperture
import Mathlib.Tactic.Linarith

/-! The three inputs of the budget hold in every ordered homogeneous phase with
two equally magnetized colours: the state disintegrates over its environment,
the signs decorrelate in the mean, and a large square of a plane predicts as
well as the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open MeasureTheory
open Mark (Axes)
open Color (IsAligned Disintegrates)
open Markov (level given)
open PhaseDiagram (LatticeBond)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem two_le_of_axes (E : Axes N) : 2 ≤ N.val := by
  have h1 : Orthonormal ℝ ![E.p, E.q] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [E.norm_p, E.norm_q, E.orthogonal, E.inner_qp]
  simpa using h1.linearIndependent.fintype_card_le_finrank

theorem selected (hβ : 0 < β) (h : IsPhase β ν) (hE : IsAligned E ν) :
    ∃ e : Spin N, Frozen.IsSelectedState β e 0 ν ∧ 0 ≤ ⟪e.val, E.p⟫_ℝ ∧ 0 ≤ ⟪e.val, E.q⟫_ℝ := by
  obtain ⟨e, he, hs, hp⟩ := Compact.exists_direction hβ h hE
  refine ⟨e, hs, hp.le, ?_⟩
  have h1 := hE.equal
  have h2 := hE.positive
  rw [he, real_inner_smul_right, real_inner_smul_right] at h1
  rw [he, real_inner_smul_right, real_inner_comm] at h2
  have h3 : spontaneousMagnetization N β ≠ 0 := fun h0 => by simp [h0] at h2
  have h4 := mul_left_cancel₀ h3 h1
  rw [real_inner_comm, ← h4, real_inner_comm]
  exact hp.le

theorem disintegrates (hβ : 0 < β) (h : IsPhase β ν) (hE : IsAligned E ν) :
    Disintegrates β 0 E ν := by
  obtain ⟨e, hs, hp, hq⟩ := selected hβ h hE
  exact Local.disintegrates hs hβ hp hq (zero_mul _) (zero_mul _)

theorem signDecay (hβ : 0 < β) (h : IsPhase β ν) (hE : IsAligned E ν) : SignDecay β E ν := by
  obtain ⟨e, hs, -, -⟩ := selected hβ h hE
  obtain ⟨c, hc, hd⟩ := Local.exists_decays N hβ hE.positive 0
  exact ⟨c, hc, 18, (hd ν e 0 0 E hs le_rfl le_rfl hE.equal.le (zero_mul _) (zero_mul _)).bound⟩

theorem patchBound (hN : 2 ≤ N.val) (hβ : 0 < β) (h : IsPhase β ν) : PatchBound ν := by
  classical
  obtain ⟨C, hC, ha⟩ := Markov.aperture hN hβ h
  refine ⟨C, fun n D c F hD hF => ?_⟩
  obtain ⟨I, b, f, hf, he, hb⟩ := hF
  let o : Site := Pi.single 0 n
  have o0 : o 0 = n := Pi.single_eq_same _ _
  have o1 : o 1 = 0 := Pi.single_eq_of_ne (by decide) _
  have o2 : o 2 = 0 := Pi.single_eq_of_ne (by decide) _
  have hs {x : Site} (hx : x ∈ {x : Site | x 0 ≤ n - 3 ∧ 3 * (n - x 0) ≤ D ∧ 3 * |x 1| ≤ D ∧
      3 * |x 2| ≤ D}) : x - o ∈ box (D/3) ∧ x 0 + 1 ≤ o 0 := by
    obtain ⟨h0, h1, h2, h3⟩ := hx
    refine ⟨(PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_, by omega⟩
    rw [Pi.sub_apply]
    have a1 := abs_le.mp (show |x 1| ≤ ((D/3 : ℕ) : ℤ) by omega)
    have a2 := abs_le.mp (show |x 2| ≤ ((D/3 : ℕ) : ℤ) by omega)
    fin_cases i
    · change _ ≤ x 0 - o 0 ∧ x 0 - o 0 ≤ _; omega
    · change _ ≤ x 1 - o 1 ∧ x 1 - o 1 ≤ _; omega
    · change _ ≤ x 2 - o 2 ∧ x 2 - o 2 ≤ _; omega
  have hp : (Markov.patch 0 o D : Set Site) = patch n D := by
    ext x
    rw [Finset.mem_coe, Markov.mem_patch, PhaseDiagram.Pressure.box_mem_iff]
    simp only [patch, Set.mem_ofPred_eq, abs_le, Pi.sub_apply, Fin.forall_fin_succ, Fin.isValue,
      IsEmpty.forall_iff, and_true]
    change ((_ ≤ x 0 - o 0 ∧ x 0 - o 0 ≤ _) ∧ (_ ≤ x 1 - o 1 ∧ x 1 - o 1 ≤ _) ∧
      (_ ≤ x 2 - o 2 ∧ x 2 - o 2 ≤ _)) ∧ x 0 = o 0 ↔ _
    constructor <;> intro hx <;> omega
  let G (e : ↥I) : C(SpinConfiguration N, ℝ) := ⟨f e.val, (hf e.val e.property).1⟩
  have hsum : ⇑(∑ e : ↥I, b e.val • G e) = F := by
    funext σ
    rw [he, ContinuousMap.coe_sum, Finset.sum_apply, ← Finset.sum_coe_sort I fun e => b e * f e σ]
    rfl
  have h1 := ha 0 o D (fun e : ↥I => b e.val) G (fun e => {e.val.1, target e.val})
    (fun e => (ContinuousMap.norm_le _ zero_le_one).mpr fun σ => (hf e.val e.property).2.2.1 σ)
    (fun e => Finset.card_le_two) (fun e => by
      rw [Finset.coe_pair]
      exact (hf e.val e.property).2.1) (fun e x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hs (hf e.val e.property).2.2.2.1
      · rw [Finset.mem_singleton.mp hx]
        exact hs (hf e.val e.property).2.2.2.2)
  rw [hsum, hp, o0, Finset.sum_coe_sort I fun e => |b e|] at h1
  have hb0 : 0 ≤ ∑ e ∈ I, |b e| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD0 : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  refine h1.trans (mul_le_mul ?_ (pow_le_pow_left₀ hb0 hb 2) (sq_nonneg _) (by positivity))
  exact div_le_div_of_nonneg_left hC.le hD0 (by linarith only)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
