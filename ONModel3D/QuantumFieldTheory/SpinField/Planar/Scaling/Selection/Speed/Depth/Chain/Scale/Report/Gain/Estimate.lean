module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Choose one spatial exponent for the second moment and the
target moment. Only then fix the discount of the common window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Filter Real Reference
open Residue.Sheet (Point)
open Meet (PositiveScale window)
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {m k a : ℕ} {L κ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {u : Letters A} {p q : ℕ → ℤ → Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Detector A X}

open Residue.Sheet (offset)

omit [MeasurableSingletonClass A] in
private theorem included {C M : ℝ} (hC : 0 < C) (hM : M ≤ C)
    {s : Test w L} (hs : 0 ≤ 1 - log s.2)
    (h : ∀ j : ℤ, 4 * offset (1/(4*C)) j ≤ 1 - log s.2 →
      strong 2 a p q s.1.1 (s.1.2.val+j) ≤ √s.2) : near p q a M s := by
  intro j hj
  refine h j ?_
  rw [offset,← mul_assoc,show 4*(1/(4*C)) = C⁻¹ by field_simp,inv_mul_le_iff₀ hC]
  exact hj.trans (mul_le_mul_of_nonneg_right hM hs)

theorem Improve.estimate (h : Improve l w m D p q)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ) (hw : PositiveScale l w)
    {τ : ℝ} (hτ : 0 < τ) (h₀ : Initial l w m p q τ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, 4 ≤ a ∧ ∃ γ > (0:ℝ), Estimate l w D p q m k a γ := by
  have hr := h.reaches h₀ hp hq hw hτ
  obtain ⟨a₂,h₂,hcent₂⟩ := h.center hp hq hw hr 2 le_rfl
  obtain ⟨aₖ,_,hcentₖ⟩ := h.center hp hq hw hr k hk
  let a := max a₂ aₖ
  have ha : 4 ≤ a := h₂.trans (le_max_left _ _)
  obtain ⟨C₂,hC₂,hu₂⟩ := hcent₂ a ha
  obtain ⟨Cₖ,_,huₖ⟩ := hcentₖ a ha
  let C := max C₂ Cₖ
  have hC : 0 < C := hC₂.trans_le (le_max_left _ _)
  refine ⟨a,ha,1/(4*C),by positivity,?_⟩
  intro L N ε hε
  obtain ⟨B₂,hB₂,hb₂⟩ := hu₂ L N ε hε
  obtain ⟨Bₖ,_,hbₖ⟩ := huₖ L N ε hε
  obtain ⟨δ,hδ,he⟩ := uniform (hb₂.and (hbₖ.and (radius hw m L).large))
  refine ⟨max B₂ Bₖ,hB₂.trans_le (le_max_left _ _),δ,hδ,?_⟩
  filter_upwards [he] with n hn i hi H hH hu hnear
  let s : Test w L := (⟨n,i,hi⟩,H)
  obtain ⟨hb₂,hbₖ,hlarge⟩ := hn i hi H hH hu
  have hs : 0 ≤ 1 - log s.2 := zero_le_one.trans hlarge
  obtain ⟨h₂,hshift⟩ := hb₂ (included (s := s) hC (le_max_left _ _) hs hnear)
  have hk' := (hbₖ (included (s := s) hC (le_max_right _ _) hs hnear)).1
  have ht : 0 ≤ price D p q s := add_nonneg (norm_nonneg _) (sq_nonneg _)
  refine ⟨max_le ?_ ?_,?_⟩
  · exact (distance_antitone 2 (le_max_left _ _) _ _).trans
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht))
  · exact (distance_antitone k (le_max_right _ _) _ _).trans
      (hk'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))
  intro t ht
  exact (hshift t ht).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg H)))

theorem Improve.envelope (h : Improve l w m D p q)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ) (hu : ∀ B x, 0 < entries u B x)
    (hw : PositiveScale l w) (hm : 0 < m)
    {τ : ℝ} (hτ : 0 < τ) (h₀ : Initial l w m p q τ) :
    let r := Meet.scale (fun n => gap D p q n 0) w m
    ∃ a : ℕ → ℕ, ∀ k : ℕ, 2 ≤ k → ∀ L > (0:ℝ),
      Meet.Envelope l (fun n => L * window r n) r (strong k (a k) p q) := by
  intro r
  choose a ha using fun k : ℕ => h.estimate hp hq hw hτ h₀ (max k 2) (le_max_right _ _)
  refine ⟨a,fun k hk => ?_⟩
  obtain ⟨ha',γ,hγ,he⟩ := ha k
  rw [max_eq_left hk] at he
  exact he.envelope hp hq hu hw hm (by omega) hγ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
