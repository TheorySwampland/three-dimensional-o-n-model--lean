module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Direct

/-! All deterministic losses are expressed at the common depth.
The factor from the long-edge terms is of order thirty-three, and
the four remaining powers are paid in the final score truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

def insertionPrice (k : ℕ) (W : Grid.Window) :=
  3 + splitMeanPrice k W * 4 ^ 27 + correctionPrice k W * 4 ^ 33

theorem insertionPrice_pos (k : ℕ) (W : Grid.Window) : 0 < insertionPrice k W := by
  have hs := splitMeanPrice_pos W k
  have hc := correctionPrice_pos W k
  unfold insertionPrice
  positivity

theorem insertion_price (k : ℕ) (W : Grid.Window) {t M d e H : ℝ}
    (hM : 1 ≤ M) (ht : 1 ≤ t) (ht' : t ≤ 4 * M)
    (hd : 0 ≤ d) (he : e ≤ d) (hh : H ≤ d) :
    let X := insertionPrice k W * M ^ 33 * d
    d ≤ X ∧ splitMeanPrice k W * t ^ 27 * e ≤ X ∧
      2 * H + correctionPrice k W * t ^ 33 * e ≤ X := by
  have hs := splitMeanPrice_pos W k
  have hc := correctionPrice_pos W k
  have hp := zero_le_one.trans ht
  have hm := zero_le_one.trans hM
  have h₁ : d ≤ M ^ 33 * d := le_mul_of_one_le_left hd (one_le_pow₀ hM)
  have h₂ : splitMeanPrice k W * t ^ 27 * e ≤
      splitMeanPrice k W * 4 ^ 27 * M ^ 33 * d := by
    refine (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ splitMeanPrice k W * t ^ 27)).trans ?_
    have hh' : t ^ 27 ≤ 4 ^ 27 * M ^ 33 := by
      refine (pow_le_pow_left₀ hp ht' 27).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide)) (by positivity)
    rw [mul_assoc (splitMeanPrice k W) (4 ^ 27)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hs.le) hd
  have h₃ : correctionPrice k W * t ^ 33 * e ≤
      correctionPrice k W * 4 ^ 33 * M ^ 33 * d := by
    refine (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ correctionPrice k W * t ^ 33)).trans ?_
    rw [mul_assoc (correctionPrice k W) (4 ^ 33), ← mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp ht' 33) hc.le) hd
  have h₄ : 0 ≤ splitMeanPrice k W * 4 ^ 27 * M ^ 33 * d := by positivity
  have h₅ : 0 ≤ correctionPrice k W * 4 ^ 33 * M ^ 33 * d := by positivity
  dsimp only [insertionPrice]
  constructor
  · linarith only [hd, h₁, h₄, h₅]
  constructor
  · linarith only [hd, h₁, h₂, h₅]
  linarith only [hd, h₁, hh, h₃, h₄]

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r L : ℕ}
    {R A a D q M d E : ℝ}

theorem HeightChange.mono {N : Nets} {W : Grid.Window} {p : Part} {ω : Sample} {k : Label}
    (h : N.HeightChange W ν p r ω k d) (hle : d ≤ E) :
    N.HeightChange W ν p r ω k E := by
  obtain ⟨g, hi, hj, hx⟩ := h
  exact ⟨g, hi, hj.trans hle, hx⟩

/-- Input at a single height-averaged scale. The long and short
comparison errors are measured before taking the square root. -/
structure InputAt (ν : Grid.Law) (r L : ℕ) (d E : ℝ) : Prop where
  centers : ∀ ω k, N.anchor ω k = 0 → N.CentralPair W ν r L ω k
  long : ∀ ω k, N.anchor ω k = 0 → N.MeanLong W ν r ω k E
  split : ∀ p ω k, N.anchor ω k = 0 →
    (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤
      splitMeanPrice N.k W * N.depth k.1 ^ 27 * Real.sqrt E
  first : ∀ p ω k, N.anchor ω k = 0 →
    (∫ η, N.affineChange W ν r p (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤
      leverPrice N.k * N.depth k.1 ^ 4 * d

theorem mean_insertion (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hM : 1 ≤ M) (hmax : ∀ b, N.depth b ≤ 4 * M)
    (h : Chain.Report.Schedule ν W N.k R A L) (hp : PriceAt N.k W L)
    (hexp : ∀ b, N.depth b ≤ Real.exp (L : ℝ))
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (hE : Real.sqrt E ≤ d) (hL : Real.exp (-(L : ℝ)) ≤ d)
    (h₀ : N.InputAt W ν r L d E) :
    N.MeanInsertion W ν r (insertionPrice N.k W * M ^ 33 * d) := by
  intro p ω k hk
  have hd := (Real.sqrt_nonneg E).trans hE
  obtain ⟨h₁, h₂, h₃⟩ := insertion_price N.k W hM (N.depth_one k.1) (hmax k.1) hd hE hL
  have hprice := leverPrice_pos N.k
  refine ⟨(h₀.first p ω k hk).trans (mul_le_mul_of_nonneg_left h₁ (by positivity)),
    (h₀.split p ω k hk).trans h₂, ?_⟩
  exact (N.pair_height W hν hc p h hp (hexp k.1) (hcount k.1) hk
    (fun z => h₀.centers z k) (h₀.long ω k hk)).mono h₃

theorem wallSmall_of_inputs (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (he : Function.Even W.value) (hr : 6 * N.reach ≤ r) (hr' : 0 < r)
    (hm : 1 ≤ M) (hmax : ∀ b, N.depth b ≤ 4 * M)
    (h : Chain.Report.Schedule ν W N.k R A L) (hp : PriceAt N.k W L)
    (hexp : ∀ b, N.depth b ≤ Real.exp (L : ℝ))
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hE : Real.sqrt E ≤ D * M ^ q * Real.exp (-(a * M)))
    (hL : Real.exp (-(L : ℝ)) ≤ D * M ^ q * Real.exp (-(a * M)))
    (h₀ : N.InputAt W ν r L (D * M ^ q * Real.exp (-(a * M))) E) :
    N.WallSmall W ν r (a / 2) (gainPrice N.k W (insertionPrice N.k W * D)) (q + 37) M := by
  have ht := N.mean_insertion W hν hc hm hmax h hp hexp hcount hE hL h₀
  have hM := zero_lt_one.trans_le hm
  rw [show q + 37 = (q + 33) + 4 by ring]
  refine N.wallSmall_of_mean W hν hc he hr hr' hm hmax ha
    (mul_nonneg (insertionPrice_pos N.k W).le hD) (by positivity) ?_
  rw [Real.rpow_add hM, Real.rpow_ofNat]
  convert ht using 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
