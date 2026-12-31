module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Pass

/-! Consecutive passes compose by adding readings. Their estimates
compose multiplicatively after charging the common intermediate scale
only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset
open Recovery.Letter (Word)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {Ω : Type*}

namespace Pass

def follow (p q : Pass A E m r) : Pass A E m r where
  advance := q.advance.comp p.advance
  edit w := p.edit w + (q.edit w).comp p.advance
  inner w v h := by rw [p.inner w v h,q.inner w v h]

theorem Exact.follow {p q : Pass A E m r} {V : Word A m → ℝ} {O O' O'' : E →L[ℝ] ℝ}
    (hp : p.Exact V O O') (hq : q.Exact V O' O'') : (p.follow q).Exact V O O'' := by
  intro x
  simp only [Pass.follow,_root_.add_apply,ContinuousLinearMap.comp_apply,mul_add,sum_add_distrib]
  rw [← add_assoc,hp,hq]

end Pass

structure Tests (Ω : Type*) (A E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) where
  row : Ω → Word A m → ℝ
  read : Ω → ℕ → E →L[ℝ] ℝ

def Available (Z : Tests Ω A E m) (r : ℕ) (W : ℕ → ℝ) (a c : ℕ) (K : ℝ) :=
  ∃ p : Pass A E m r, (∀ ω, p.Exact (Z.row ω) (Z.read ω a) (Z.read ω c)) ∧
    ∀ x, W c * ‖p.advance x‖ ≤ K * (W a * ‖x‖)

namespace Available

variable {Z : Tests Ω A E m} {W : ℕ → ℝ} {a b c : ℕ} {K L : ℝ}

theorem mono (h : Available Z r W a c K) (ha : 0 ≤ W a) (hs : K ≤ L) :
    Available Z r W a c L := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,fun x => (he x).trans
    (mul_le_mul_of_nonneg_right hs (mul_nonneg ha (norm_nonneg x)))⟩

theorem follow (h : Available Z r W a b K) (h' : Available Z r W b c L) (hl : 0 ≤ L) :
    Available Z r W a c (K*L) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := h'
  refine ⟨p.follow q,fun ω => (hp ω).follow (hq ω),fun x => ?_⟩
  rw [mul_comm K L,mul_assoc]
  exact (hf _).trans (mul_le_mul_of_nonneg_left (he x) hl)

end Available
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
