module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Size
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Entire

/-! The common row bound controls all powers of an insertion on a spaced word. Every fixed ordered word is an entire vector, even if its initial time gap is smaller. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical.Rotation (Positive Spaced Start prepend mirrorPair chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (insertionPointCenters)
open Half (Side Space gram axis)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}
    {i : Fin 3} {x : Config 2 k} {y : Config 2 l} {t : ℝ}

open Long.Profile (gain gain_lt gain_gt)
open Real (log exp)
variable {C r : ℝ}
variable [f.NeBot] (h : Limit.Joint ν η f v)

theorem gap_along (hc : Scale.Along ν η C f v) (hC : 0 < C) (hη : 0 < η) (hη' : η < 1/8)
    (hr : 0 < r) (hr' : r ≤ 1) (a : Fin k → Tag) (hx : Spaced i r x) :
    ‖vector h i a x‖ ≤ (price C η r * log (exp 1 + k)^2)^k := by
  let B := price C η r * log (exp 1 + k)^2
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (price_one hC hη' hr hr')
    (one_le_pow₀ (Critical.Rotation.log_length_ge _))
  have he := (inner_self_eq_norm_sq (𝕜 := ℂ) (vector h i a x)).symm.trans
    (congrArg Complex.re (inner h a a (hx.positive hr) (hx.positive hr)))
  rw [Complex.ofReal_re] at he
  have hg : ∀ j b, j ≠ b →
      r/2 < |mirrorPair i x x j i - mirrorPair i x x b i| :=
    fun _ _ hn => (half_lt_self hr).trans_le (hx.reflected _ _ hn)
  have hu := Cartesian.ordered_along h hc (half_pos hr) ((half_le_self hr.le).trans hr')
    (charge ∘ Fin.append a a) (color ∘ Fin.append a a) hg
  simp only [Fintype.card_fin] at hu
  apply (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB) k)).mp
  change ‖vector h i a x‖^2 ≤ (B^k)^2
  rw [sq (B^k),← pow_add]
  refine (he.trans_le (le_abs_self _)).trans (hu.trans ?_)
  have := Scale.height_pos (k+k)
  exact scale_le hB (by positivity) (cost_le hC hη hr k) _

theorem gap (hc : Scale.Control ν η C) (hC : 0 < C) (hη : 0 < η) (hη' : η < 1/8)
    (hr : 0 < r) (hr' : r ≤ 1) (a : Fin k → Tag) (hx : Spaced i r x) :
    ‖vector h i a x‖ ≤ (price C η r * log (exp 1 + k)^2)^k :=
  gap_along h (hc.along h.selected) hC hη hη' hr hr' a hx

theorem growth_along (hc : Scale.Along ν η C f v) (hC : 0 < C) (hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1) (hrt : r ≤ t) (a : Tag)
    (w : Start 4 i) (hx : Spaced i r w.positions) (n : ℕ) :
    ‖chain h a t w n‖ ≤
      (price C η r * log (exp 1 + (n:ℝ) + w.length)^2)^(n+w.length) := by
  simpa only [chain,Nat.cast_add,add_assoc] using
    gap_along h hc hC hη hη' hr hr' (chainLabels a n w.labels) (spaced_chain hx ht hrt n)

theorem growth (hc : Scale.Control ν η C) (hC : 0 < C) (hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1) (hrt : r ≤ t) (a : Tag)
    (w : Start 4 i) (hx : Spaced i r w.positions) (n : ℕ) :
    ‖chain h a t w n‖ ≤
      (price C η r * log (exp 1 + (n:ℝ) + w.length)^2)^(n+w.length) :=
  growth_along h (hc.along h.selected) hC hη hη' ht hr hr' hrt a w hx n

theorem analytic (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (a : Tag) (w : Start 4 i)
    (m : ℕ) (z : ℂ) : Summable (fun n : ℕ =>
      ‖(z ^ n / (n.factorial : ℂ)) • chain h a t w (n + m)‖) := by
  obtain ⟨C,hC,hc⟩ := h.regular
  obtain ⟨r,hr,hr',hrt,hx⟩ := spaced_small w.positive ht
  exact entire (price_one hC hη' hr hr') (growth_along h hc hC hη hη' ht hr hr' hrt a w hx) m z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion
end
