module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Step

/-! Prefix bounds for the drift with the two arbitrary endpoint marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

variable {p δ B C ζ e C₀ : ℝ}

def driftPrefix (P : Board μ s w R K J) (S : Low.Stop P.T) (act : ℕ → Record K → Prop)
    (I I' : Mark R) (ξ : Record K) (s : ℕ) :=
  ∑ j ∈ range s, raise Report.final (P.coeff I) (P.coeff I') Report.table j
    (held (live act) (P.F S) j ξ)

/-- A majorant for every drift prefix with the same moment orders as the heat. -/
def Drift (P : Board μ s w R K J) (S : Low.Stop P.T) (act : ℕ → Record K → Prop)
    (p δ B C : ℝ) : Prop :=
  ∀ I I', ∃ f : Record K → ℝ, Two S.chance.tree p δ B C I I' f ∧
    ∀ ξ, Rough K (P.driftPrefix S act I I' ξ) (f ξ)

theorem drift : ∃ C > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {s w : ℝ} {K J R : ℕ} {P : Board μ s w R K J} {S : Low.Stop P.T}
    {act : ℕ → Record K → Prop} {p δ B ζ e C₀ : ℝ},
    AtStop (P := P) S act → 0 < p → 0 ≤ B → e ≤ 1 →
    DriftBound S P.Q P.site P.m J P.Λ act p δ B e ζ C₀ → P.Drift S act p δ B C := by
  obtain ⟨C,hC,h⟩ := Schatten.rough_held
  refine ⟨C,hC,fun {Ω} _ {μ s w K J R P S act p δ B ζ e C₀} hs hp hB he hd I I' => ?_⟩
  obtain ⟨f,hf,h₁,_⟩ := hd (P.F S) (fun j ξ _ => P.F_eq S j ξ) I I'
  exact ⟨_,(hf.scale hp hC.le).mono hB (mul_le_of_le_one_right hC.le he),
    (h hs.live_iff h₁).2⟩

theorem Drift.single (h : P.Drift S act p δ B C) (hs : AtStop (P := P) S act)
    (I I' : Mark R) (k : Fin K) (ξ : Record K) (hk : k.val < S.time ξ) :
    norm 4 (raise Report.final (P.coeff I) (P.coeff I') Report.table k (P.F S k ξ)) ≤
      2 * (C * width δ I * width δ I') := by
  obtain ⟨f,hf,hf'⟩ := h I I'
  have h₁ : raise Report.final (P.coeff I) (P.coeff I') Report.table k (P.F S k ξ) =
      P.driftPrefix S act I I' ξ (k.val+1) - P.driftPrefix S act I I' ξ k.val := by
    rw [driftPrefix,driftPrefix,sum_range_succ,add_sub_cancel_left,
      Schatten.held_on ((hs.live_iff k k.isLt ξ).mp hk)]
  rw [h₁]
  refine (Schatten.norm_sub_le (by norm_num) _ _).trans ?_
  rw [two_mul]
  exact add_le_add
    (((hf' ξ).norm_le (hf.nonneg ξ) k.isLt).trans (hf.weak ξ))
    (((hf' ξ).norm_le (hf.nonneg ξ) k.isLt.le).trans (hf.weak ξ))

theorem current_le (P : Board μ s w R K J) (I : Mark R) (ξ : Record K) (k : ℕ) :
    √(norm 4 (P.current I ξ k)) ≤ common (P.current I ξ) k := by
  refine le_csInf (bounds_nonempty (P.current_pos I ξ) k) ?_
  rintro _ ⟨D,_,h,hD⟩
  exact (Real.sqrt_le_sqrt (Schatten.norm_mono (by norm_num) (P.current_pos I ξ k)
    (h k le_rfl))).trans hD

theorem current_succ (P : Board μ s w R K J) (I : Mark R) (ξ : Record K) (k : ℕ) :
    P.current I ξ (k+1) = lift Report.final (P.coeff I) Report.table k (P.G (k+1) ξ) := by
  ext a b
  simp only [current,cut,frozen,Schatten.lift,of_apply]
  simp only [Nat.lt_iff_add_one_le]
  split_ifs with h
  · rw [min_eq_left (le_min h.1 h.2)]
  · rfl

theorem increment (P : Board μ s w R K J) (S : Low.Stop P.T)
    (I : Mark R) (k : Fin K) (ξ : Record K) :
    P.current I ξ (k.val+1) + lift Report.final (P.coeff I) Report.table k (P.loss k ξ) =
      lift Report.final (P.coeff I) Report.table k (P.G k ξ) +
        S.chance.noise k ξ • P.block I I k ξ +
        raise Report.final (P.coeff I) (P.coeff I) Report.table k (P.F S k ξ) := by
  rw [current_succ]
  ext a b
  have h := P.step S k k.isLt ξ (Report.table a) (Report.table b)
  rw [H,dite_eq_left k.isLt] at h
  simp only [block,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,raise,Schatten.lift,of_apply]
  split_ifs
  · linear_combination P.coeff I a * P.coeff I b * h
  · ring

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
