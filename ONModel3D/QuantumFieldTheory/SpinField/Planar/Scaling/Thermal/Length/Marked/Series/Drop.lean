module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Obstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

/-! A failed uniform lower comparison on two qualified radii forces
a strict drop of the physical charge ratio. No critical normalization
is substituted for that of the selected temperature row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Budget (IsRecord dyadicLog logb_two_pow)
open Collision.Fusion (A B)
open Return (Active)
open Weak (level level_sq)

variable {α ρ F ξ C : ℝ} {β : Band} {i j : ℕ}

def root (β : Band) (α : ℝ) (i : ℕ) :=
  IsRecord (dyadicLog (X β)) (1+α) i

theorem peak (hα : 0 ≤ α) (hi : root β α i) : Weak.Peak β i := by
  have hb := Length.positive (in_band β.property)
  intro t ht
  have he := IsRecord.of_le hi (show 1 ≤ 1+α by linarith) t ht
  unfold Weak.quotient
  apply (Real.logb_le_logb one_lt_two (div_pos (hb _) (by positivity))
    (div_pos (hb _) (by positivity))).mp
  rw [Real.logb_div (hb _).ne' (by positivity),Real.logb_div (hb _).ne' (by positivity),
    Nat.cast_pow,Nat.cast_two,Nat.cast_pow,Nat.cast_two,logb_two_pow,logb_two_pow]
  unfold dyadicLog at he
  linarith only [he]

def qualifies (α ρ F : ℝ) : Prop :=
  ∀ᶠ i : ℕ in atTop, ∀ β : Band, root β α i →
    Charge.Regular (B (XY.freeState β)) (-ρ) F (2^i)

theorem qualifies_of_regular (hα : 0 < α)
    (h : ∀ᶠ i : ℕ in atTop, ∀ β : Band,
      Charge.Regular (X β) (1+α) ((2:ℝ)^(1+α)) (2^i) →
      Charge.Regular (B (XY.freeState β)) (-ρ) F (2^i)) :
    qualifies α ρ F := by
  filter_upwards [h] with i hi β hr
  exact hi β (base (by positivity) hr)

def ratio (β : Band) (i : ℕ) := B (XY.freeState β) (2^i) / level β (2^i)^2

private theorem increase {f : ℕ → ℝ} {p R : ℝ} {n : ℕ}
    (h : Charge.Regular f p R n) (hn : 0 < f n) (hC : R ≤ C) :
    Charge.Regular f p C n :=
  fun i hi hin => (h i hi hin).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) hn.le)

theorem drop (hα : 0 < α) (hξ : 0 < ξ)
    (hB : (2:ℝ)^(1+α) ≤ C) (hF : F ≤ C) (hc : ξ⁻¹ ≤ C)
    (hij : i+10 ≤ j) (hi : root β α i) (hj : root β α j)
    (h₁ : Charge.Regular (B (XY.freeState β)) (-ρ) F (2^i))
    (h₂ : Charge.Regular (B (XY.freeState β)) (-ρ) F (2^j))
    (hw : ¬ Wide α ρ C β i j) : ratio β j < ξ * ratio β i := by
  have hb := in_band β.property
  have hp := Length.positive hb
  have ha := (Active.band β).amplitude_pos
  have hA (t : ℕ) : 0 < A (XY.freeState β) (2^t) := div_pos (hp _) (by positivity)
  have h₃ : A (XY.freeState β) (2^j) * B (XY.freeState β) (2^i) >
      C * (A (XY.freeState β) (2^i) * B (XY.freeState β) (2^j)) := by
    refine lt_of_not_ge fun he => hw ⟨hij,?_,?_,?_,?_,he⟩
    · exact increase (base (β := β) (by positivity) hi) (hp _) hB
    · exact increase (base (β := β) (by positivity) hj) (hp _) hB
    · exact increase h₁ (ha _) hF
    · exact increase h₂ (ha _) hF
  have hz := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hc (mul_pos (hA i) (ha (2^j))).le) h₃
  rw [inv_mul_lt_iff₀ hξ] at hz
  unfold ratio
  rw [level_sq hb,level_sq hb]
  change B _ (2^j) / A (XY.freeState β) (2^j) <
    ξ * (B _ (2^i) / A (XY.freeState β) (2^i))
  rw [← mul_div_assoc, div_lt_div_iff₀ (hA j) (hA i)]
  linarith only [hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
