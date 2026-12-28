module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Calibration

/-! Microscopic realization by bounded magnetic observations.

`template` chooses a positive sine parameter common to a finite family
of nonsingular template pairings. For any number of cells in the
resulting neighborhoods, `grid` and `project` give bounded local
observations and an exact right inverse. The resulting tilt reads only
the original probability measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Grid

open MeasureTheory Filter Real Finset

variable {n : ℕ} {I : Type*} [Fintype I]

def polynomial (G : Grid n I) (μ : FieldLaw 2) (b : Fin n → I → ℝ) :=
  ∫ ω, ∏ i, (1 + ∑ j, G.read i j ω * b i j) ∂μ.toMeasure

theorem size_bound (G : Grid n I) (hG : 0 ≤ G.B) {c : I → ℝ} {r : ℝ}
    (hc : ∀ j, |c j| ≤ r) : G.size c ≤ Fintype.card I * (G.B * r) := by
  have he := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (hc j) hG)
  simpa only [size, sum_const, card_univ, nsmul_eq_mul] using he

variable {N : ℕ → ℕ} (G : ∀ m, Grid (N m) I) (μ : FieldLaw 2)
    (a : ∀ m, Fin (N m) → I → ℝ) (L : ∀ m, Fin (N m) → I → Field 2)
    (hs : ∀ m i, (G m).size (a m i) ≤ 1/2)

/-- A calibration on actual probability measures from weight estimates
and scalar identities for the base-field polynomials. -/
def calibration {p : Seminorm ℝ (SpinTest 2)} {M : SpinTest 2 → ℝ}
    {b d σ C : ℝ} (hb : 1 < b) (hd : 0 < σ) (he : σ < 2*d-3)
    (hc : 0 ≤ C) (hp : Continuous p) (hm : ∀ f, p f ≤ 1 → M f ≤ C)
    (hn : ∀ᶠ m in atTop, (N m : ℝ) ≤ C * (b^3)^m)
    (hl : ∀ᶠ m in atTop, ∀ f, p f ≤ 1 → ∀ i,
      (G m).size (fun j => L m i j f) ≤ C * (b ^ (-d))^m)
    (hz : ∀ᶠ m in atTop, ∀ f, p f ≤ 1 →
      Layers m C (b^3 * (b ^ (-d))^2) (b ^ (-σ))
        ((G m).polynomial μ (fun i j => a m i j + L m i j f))
        ((G m).polynomial μ (a m)) (M f)) :
    Tilt.Calibration (fun m => (G m).tilt μ (a m) (L m) (hs m)) p M where
  b := b
  d := d
  σ := σ
  C := C
  scale := hb
  decay := hd
  exponent := he
  nonneg := hc
  continuous := hp
  envelope := hm
  count := hn
  weight := .of_forall fun m => (G m).lower (a m) (hs m)
  linear := hl.mono fun m h f hf i x => ((G m).response_bound (L m) i x f).trans (h f hf i)
  layers := by
    filter_upwards [hz] with m h f hf
    rw [(G m).partition, (G m).partition]
    simpa only [polynomial, map_zero, add_zero] using h f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Grid
