module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Ceiling

/-!
# Uniform clock bounds on the original volume

The moment order and the constants are fixed before the scale.
Only the interior accuracy depends on the terminal scale. A single
accuracy works for every smaller dyadic displacement.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Relative (duration_pos)
open Twist.Row.Retain (Arrival)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ} {m : ℕ}

private theorem enlarge {a b C D R : ℝ} (h : C ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : R ≤ C * a * b) : R ≤ D * a * b :=
  hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha) hb)

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (hr : ρ < 3) (hm : 1 ≤ m) : Estimate ν ρ m := by
  obtain ⟨C₁,h₁,b₁⟩ := panel hν hρ hr 1
  obtain ⟨C₂,h₂,b₂⟩ := panel hν hρ hr 2
  obtain ⟨L,hL,b₃⟩ := diagonal hν hρ hr h₁
  obtain ⟨M,G,hM,_,hG,b₄⟩ := grain hν hρ hr m
  let A := C₁ * ((2:ℝ)^5)^3
  let B := C₂ * ((2:ℝ)^5)^(3*2)
  let P := 27 + ((2:ℝ)^5)^3 * G
  let C := 1 + L + 2*A + B + P
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hp : 0 < P := by unfold P; positivity
  have hc : 1 ≤ C ∧ L ≤ C ∧ 2*A ≤ C ∧ A ≤ C ∧ B ≤ C ∧ P ≤ C := by
    unfold C
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hp,hL]
  obtain ⟨hC,hl,hx,hf,hs,hn⟩ := hc
  refine ⟨C,hC,fun k => ?_⟩
  obtain ⟨δ₁,e₁,h₁'⟩ := b₁ k
  obtain ⟨δ₂,e₂,h₂'⟩ := b₂ k
  obtain ⟨δ₃,e₃,h₃'⟩ := b₃ k
  obtain ⟨δ₄,e₄,h₄'⟩ := b₄ k
  have hd := lt_min (lt_min e₁ e₂) (lt_min e₃ e₄)
  refine ⟨_,hd,?_⟩
  intro S hq hq' hi hj hu h ho
  have u : Intact S k := ⟨hq,hq',hi,hj,hu,ho⟩
  have hd₁ := h.mono hd ((min_le_left ..).trans (min_le_left ..))
  have hd₂ := h.mono hd ((min_le_left ..).trans (min_le_right ..))
  have hd₃ := h.mono hd ((min_le_right ..).trans (min_le_left ..))
  have hd₄ := h.mono hd ((min_le_right ..).trans (min_le_right ..))
  have hF := h₁' S u hd₁
  have hS := h₂' S u hd₂
  have hR := row_nonneg S k
  have ht := duration_pos hν ρ k
  constructor
  · intro i hik
    exact enlarge hl (NearLeg.width_pos hν ρ i).le hR (h₃' S u hd₃ hF i hik)
  · intro i hik
    exact enlarge hx ht.le hR (hF.cross u hν hρ (zero_le_one.trans h₁) hik)
  · have he := hF.read u hν hρ (zero_le_one.trans h₁)
    simp only [pow_one, Nat.mul_one] at he
    exact enlarge hf ht.le hR he
  · exact enlarge hs (sq_nonneg _) hR (hS.read u hν hρ (zero_le_one.trans h₂))
  intro i hik
  obtain ⟨H,hH,he⟩ := Grain.near (h₄' S u hd₄) u hν hG hm hM hik
  exact ⟨H,hH,enlarge (mul_le_mul_of_nonneg_right hn (factor_pos k i m).le)
    (duration_pos hν ρ i).le hR he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
