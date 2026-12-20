module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite lists of possible leaf center sets in
continuity/scalar-variance/path.md, lines 26–28. Every child offset is
given in units of the next smaller grid. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

theorem spread_grid {w a : ℕ} (hw : 33 ≤ w) (ha : 0 < a) {c p : Site}
    (h : dist p c ≤ 32 * (a:ℝ)) :
    ∃ d ∈ box w, dist p (c + a • d) ≤ (a:ℝ) := by
  have hpos : 0 < (a:ℤ) := by exact_mod_cast ha
  have hs : p-c ∈ box (32*a) := by
    rw [mem_box_norm, ← dist_eq_norm]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  let d : Site := fun i => (p-c) i / (a:ℤ)
  refine ⟨d, (Pressure.box_mem_iff d w).mpr fun i => ?_, ?_⟩
  · have hb := (Pressure.box_mem_iff _ _).mp hs i
    push_cast at hb
    have hlo : (-33:ℤ) ≤ d i := (Int.le_ediv_iff_mul_le hpos).mpr (by omega)
    have hhi : d i < (33:ℤ) := (Int.ediv_lt_iff_lt_mul hpos).mpr (by omega)
    omega
  · rw [dist_eq_norm, ← mem_box_norm, Pressure.box_mem_iff, ← sub_sub]
    intro i
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
    simp only [Pi.sub_apply, d]
    have he := Int.emod_add_mul_ediv (p i - c i) (a:ℤ)
    have hn := Int.emod_nonneg (p i - c i) hpos.ne'
    have ht := Int.emod_lt_of_pos (p i - c i) hpos
    omega

def spreadCount : ℕ := (67^3)^2

theorem spreadCount_pos : 0 < spreadCount := by
  unfold spreadCount
  positivity

/-- Candidate sets before imposing the geometric conditions. -/
def spreadList (W : Finset Site) (r : ℕ) : ℕ → Site → Finset (Finset Site)
  | 0, c => {{c}}
  | n+1, c =>
    let choices := W.biUnion fun d => spreadList W r n (c + (16^n*r) • d)
    (choices ×ˢ choices).image fun e => e.1 ∪ e.2

theorem mem_spreadList_succ {W : Finset Site} {r n : ℕ} {c u v : Site} {C D : Finset Site}
    (hu : u ∈ W) (hv : v ∈ W)
    (hC : C ∈ spreadList W r n (c + (16^n*r) • u))
    (hD : D ∈ spreadList W r n (c + (16^n*r) • v)) :
    C ∪ D ∈ spreadList W r (n+1) c := by
  rw [spreadList]
  exact Finset.mem_image.mpr ⟨(C,D), Finset.mem_product.mpr
    ⟨Finset.mem_biUnion.mpr ⟨u,hu,hC⟩, Finset.mem_biUnion.mpr ⟨v,hv,hD⟩⟩, rfl⟩

theorem card_spreadList (W : Finset Site) (r n : ℕ) (c : Site) :
    (spreadList W r n c).card ≤ (W.card^2) ^ (2^n - 1) := by
  induction n generalizing c with
  | zero => simp [spreadList]
  | succ n ih =>
    let choices := W.biUnion fun d => spreadList W r n (c + (16^n*r) • d)
    have hc : choices.card ≤ W.card * (W.card^2) ^ (2^n - 1) := by
      refine Finset.card_biUnion_le.trans ?_
      simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum
        (s := W) fun d _ => ih (c + (16^n*r) • d)
    rw [spreadList]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    refine (Nat.mul_le_mul hc hc).trans_eq ?_
    have he : 2^(n+1)-1 = (2^n-1)*2 + 1 := by
      rw [pow_succ]
      have : 0 < 2^n := by positivity
      omega
    rw [← sq, mul_pow, ← pow_mul, he, pow_succ' (W.card^2) ((2^n-1)*2)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
