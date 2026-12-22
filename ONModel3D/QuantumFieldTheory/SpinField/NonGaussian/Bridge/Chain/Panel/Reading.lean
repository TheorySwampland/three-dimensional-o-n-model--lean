module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Split
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Compare

/-! The discrete mixed window reads the exact sum over spent marks, and the finite source bound sums over the same independent positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  {W : J → I → ℝ} {U S : Finset J} {q r : I → ℝ}

variable [DecidableEq I] {E : Type} [Fintype E] {g : Graph I E} {w : I → ℝ} {k : ℕ}

def mixed (g : Graph I E) (w : I → ℝ) (k : ℕ) (W : J → I → ℝ) (S : Finset J) (q : I → ℝ) :=
  average W S (fun Y => Probe.mixed g w k Y S q)

omit [Nonempty I] in
theorem mixed_mono (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) (hW : 0 ≤ W) (S : Finset J)
    (hr : r ≤ q) : mixed g w k W S r ≤ mixed g w k W S q :=
  average_mono hW S fun _ => Probe.mixed_mono g hw hr _ _ _

omit [Nonempty I] in
theorem mixed_nonneg (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) (hW : 0 ≤ W) (S : Finset J)
    (hq : 0 ≤ q) : 0 ≤ mixed g w k W S q :=
  average_nonneg hW S fun Y => Probe.mixed_nonneg g hw hq Y S k

omit [Nonempty I] in
theorem mixed_cont (g : Graph I E) (w : I → ℝ) (k : ℕ) (W : J → I → ℝ) (S : Finset J) :
    Continuous (mixed g w k W S) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (Probe.mixed_cont ..)

omit [Nonempty I] in
theorem unmarked (g : Graph I E) (w : I → ℝ) (W : J → I → ℝ) (S : Finset J) :
    mixed g w 0 W S = background g W S := by
  funext q
  simp only [mixed,Probe.unmarked,background]

omit [Nonempty I] in
theorem continuous_background (g : Graph I E) (W : J → I → ℝ) (S : Finset J) :
    Continuous (background g W S) := by
  rw [← unmarked g 0 W S]
  exact mixed_cont ..

omit [Nonempty I] in
theorem background_mono (g : Graph I E) (hW : 0 ≤ W) (S : Finset J) (hr : r ≤ q) :
    background g W S r ≤ background g W S q := by
  rw [← unmarked g 0 W S]
  exact mixed_mono g le_rfl _ hW _ hr

omit [Nonempty I] in
theorem background_nonneg (g : Graph I E) (hW : 0 ≤ W) (S : Finset J) (q : I → ℝ) :
    0 ≤ background g W S q :=
  average_nonneg hW S fun Y => div_nonneg
    (Finset.sum_nonneg fun _ _ => Sector.residual_nonneg ..) (by positivity)

theorem background_empty (g : Graph I E) (W : J → I → ℝ) (q : I → ℝ) :
    background g W ∅ q = 1 := by
  simp only [background,Probe.harmonic,Probe.signs,Finset.powerset_empty,
    Finset.sum_singleton,Finset.sdiff_empty,Probe.doubled,Finset.sum_empty,
    zero_add,Sector.residual_zero,Finset.card_empty,pow_zero,div_one]
  exact average_empty _ _

theorem mixed_bound (g : Graph I E) (hw : 0 ≤ w) (hW : 0 ≤ W)
    (hs : S.Nonempty) (hq : 0 ≤ q) :
    LeeYang.Truncation.WindowBound S.card (Projection.power g w q)
      (fun k => mixed g w k W S q) := by
  exact LeeYang.Truncation.WindowBound.sum Finset.univ (u := fun Y k =>
    (∏ j, weight W S j (Y j)) * Probe.mixed g w k Y S q)
      (fun Y _ => (Probe.mixed_bound g hw hq Y hs).scale
        (Finset.prod_nonneg fun j _ => weight_nonneg hW _ _ _))

theorem mixed_formula (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) (W : J → I → ℝ) (S : Finset J) :
    mixed g w k W S 1 = ∑ U ∈ S.powerset, ∫ r,
      Marks.total W U 1 r * background g W (S \ U) r ∂Marks.ensemble g w k := by
  have he : mixed g w k W S 1 =
      ∫ r, average W S (fun Y => Probe.terminal g Y S 1 r) ∂Marks.ensemble g w k := by
    unfold mixed average
    rw [integral_finsetSum _ (f := fun Y r =>
      (∏ j, weight W S j (Y j)) * Probe.terminal g Y S 1 r)
      (fun Y _ => (Marks.ensemble_integrable g hw k (Probe.terminal_cont ..)).const_mul _)]
    exact Finset.sum_congr rfl fun Y _ => by
      simp only [integral_const_mul,Probe.ensemble_reading g hw]
  rw [he]
  simp_rw [split]
  exact integral_finsetSum _ (fun U _ => Marks.ensemble_integrable g hw k
    (f := fun r => Marks.total W U 1 r * background g W (S \ U) r)
    ((Marks.total_cont ..).mul (continuous_background ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end
