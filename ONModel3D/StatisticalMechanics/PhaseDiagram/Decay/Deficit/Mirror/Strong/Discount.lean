module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate.Result

/-! The power saved by a positive fraction of strong insertions dominates the whole grid volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Strong

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Estimate Resample
variable {τ : ℝ} {t : ℕ}

theorem power (hX : 1 ≤ X) (h : 100*(m:ℝ) ≤ τ*o*t) :
    discount X (X^τ) o t m ≤ 2 * fall X 100 m := by
  rw [discount, two_mul]
  apply add_le_add_left
  rw [fall,fall,← Real.rpow_mul (zero_le_one.trans hX)]
  exact Real.rpow_le_rpow_of_exponent_le hX (by push_cast; linarith)

theorem order (h : 800*(q:ℝ) ≤ τ*o) (he : m ≤ 8*q*t) :
    100*(m:ℝ) ≤ τ*o*t := by
  have he' : (m:ℝ) ≤ 8*q*t := by exact_mod_cast he
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) t)]

theorem nonempty_of_size {ι : Type} {U : Finset ι} (hm : 0 < m) (h : m ≤ 8*q*#U) :
    U.Nonempty := by
  by_contra hh
  rw [not_nonempty_iff_eq_empty.1 hh,card_empty,mul_zero] at h
  omega

theorem selected (h : Bounds A i j ν R g W k K o P b s ε η r D)
    (ht : 100*q*#(D ∩ A.except n) < #D) (hl : #D ≤ q * #(isolated τ (R/W:ℝ) D ξ))
    (hu : 24*(room K b:ℝ) ≤ (R/W:ℝ)^τ)
    (h₁ : 800*(q:ℝ) ≤ τ*o) (h₂ : 800*(q:ℝ) ≤ ε*k) :
    |slice A i j ν R K W r D ξ| ≤ value P (R/W:ℝ) s ε η #D * (2*fall (R/W:ℝ) 100 #D) := by
  have hx := h.scales.ratio
  have hh := zero_lt_one.trans_le hx
  have hv := value_nonneg (zero_le_one.trans h.one) hh.le s ε η #D
  obtain ⟨hr,hY⟩ := width_ge hu
  obtain ⟨c,hc,⟨F,he,hF⟩ | ⟨S,he,hS⟩⟩ := Position.select (width_le (by positivity)) ht hl
  · exact (h.high ξ c hc _ hr F (nonempty_of_size (by omega) he) hF).trans
      (mul_le_mul_of_nonneg_left (power hx (order h₂ he)) hv)
  · exact (h.coarse ξ c hc _ hr _ (by positivity) hY S (nonempty_of_size (by omega) he) hS).trans
      (mul_le_mul_of_nonneg_left (power hx (order h₁ he)) hv)

theorem lone (h : Bounds A i j ν R g W k K o P b s ε η r D) (hm : #D ≤ 2)
    (ht : 200 ≤ ε*k) {e : Fin f} (he : Alone A K r D e) (ξ : Tag f n → Site) :
    |slice A i j ν R K W r D ξ| ≤ value P (R/W:ℝ) s ε η #D * (2*fall (R/W:ℝ) 100 #D) := by
  have hm' : (#D:ℝ) ≤ 2 := by exact_mod_cast hm
  have hx := h.scales.ratio
  exact (h.alone ξ e he).trans (mul_le_mul_of_nonneg_left (power hx (by push_cast; linarith))
    (value_nonneg (zero_le_one.trans h.one) (zero_le_one.trans hx) s ε η #D))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Strong
end
