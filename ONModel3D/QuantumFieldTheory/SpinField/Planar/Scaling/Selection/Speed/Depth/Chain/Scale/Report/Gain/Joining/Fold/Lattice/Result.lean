module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Grid.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Grid.Section

/-! Homogeneous coefficients approach translation invariance uniformly on all bounded finite tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Filter Real Reference Meet
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open StatisticalMechanics (move)
open Word.Survey (Sheet innerSheet)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m n j N B C M K : ℕ} {e : Site} {x : X} {S : Finset Site}
    {l : Filter ℕ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {D Z H δ : ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Along.close (h : Along l a T U k) (ha : PositiveScale l a)
    (hc : ∀ i, Compatible (U i)) : Close l a T U k := by
  intro B M hB
  filter_upwards [h (B+1) (M+1) (by omega),ha.large,Ancestor.extend_window ha B,absorb ha 3 M]
    with s h hl hw hb i hi h₁ h₂ x hx n hn f hf v hv
  let N := ⌈exp (B*window a s)⌉₊
  have hn' : n ≤ N := Nat.cast_le.mp (hn.trans (Nat.le_ceil _))
  have ht := h i (Ancestor.wider_offset hl hi) h₁ h₂ x hx (N+n)
    ((Nat.cast_le.mpr (by omega : N+n ≤ 1+4*N)).trans hw)
  have hy : exp (B*window a s) ≤ exp (((B+1:ℕ):ℝ)*window a s) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zero_le_one.trans hl))
  have hz := section_price (s := s) (k := k) (x := x) (δ := a s^(M+1)) (hc i)
    (Nat.le_ceil (exp (B*window a s))) f hf
    (fun g hg e he j hj => ht g hg e he j (hj.trans hy)) v hv univ
  have hu : sectionOf v univ = v := by funext i; simp [sectionOf]
  rw [hu,card_univ,Fintype.card_fin,Nat.cast_ofNat] at hz
  exact hz.trans hb

theorem close (ha : PositiveScale l a) (hq : ∀ s i S y, 0 < entries (q s i) S y)
    (hh : ∀ s i, Homogeneous (q s i)) (hz : Ancestor.BaseRow l T q U)
    (hc : ∀ i, Compatible (U i)) (hd : Integrability.PolynomialPanel l a T q U)
    (hp : Available l T q) (hs : Samples l a T U)
    (ho : ∀ k, (∀ j < k, Close l a T U j) → Omitted l a T q U k) :
    ∀ k, Close l a T U k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨C,hC⟩ := row_cost hq hz hd k 2
    exact ((high ha hq hh hc hC hp (ho k ih)).along ha hs).close ha hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
