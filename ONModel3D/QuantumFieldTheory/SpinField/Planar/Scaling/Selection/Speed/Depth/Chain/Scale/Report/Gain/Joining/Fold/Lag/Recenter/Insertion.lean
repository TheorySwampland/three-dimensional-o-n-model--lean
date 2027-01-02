module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Linearity

/-! Use the same Taylor order for all scalar insertions on a fixed finite outer list and retain the actual volume and direction in the translated estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (U : ℤ → Reference.Expansion ℕ A X) (mark : Fin 2 → A → ℝ) (s j : ℕ)

    (u : List Signal.Mark)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open Network

variable {α ι : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame α} {N : Flow.Tuning α} {r₀ : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B₀ : F.Solvable ι N r₀ o V) (i n : ℕ)


open Meet Finset

theorem column_value (x y : X) (a : ι) :
    (column B.toBasis B₀ (inserted d R U mark) i j s).partialSum (n+1) x y a =
      volume F i j * ∑ c, B₀.fold (a,c) * ∑ k, F.ends.left c k *
        ∑ h ∈ range (n+1), coeff h (inserted d R U mark s j (marks F i j k) x y) := by
  simp only [FormalMultilinearSeries.partialSum,_root_.sum_apply,Finset.sum_apply,
    measured_column,outer_coeff,← Finset.mul_sum]
  rw [sum_comm]
  refine congrArg (_ * ·) (sum_congr rfl fun c _ => ?_)
  rw [← Finset.mul_sum,sum_comm]
  exact congrArg (_ * ·) (sum_congr rfl fun k _ => (Finset.mul_sum ..).symm)

variable {l : Filter ℕ} {δ : ℕ → X}

theorem inserted_values (hw : PositiveScale l w)
    (he : ∀ M b : ℕ, ∀ᶠ D₀ in atTop, ∀ᶠ h in atTop, ∀ᶠ s in l, ∀ i ≤ depth w b s,
      ∀ x, ‖x‖ ≤ w s → ∀ y, ‖y‖ ≤ 1 → ∀ k,
      let j := depth w D₀ s
      let u := marks F i j k
      |volume F i j * ((∑ r ∈ range (h+1), coeff r (inserted d R U mark (s+1) j u x y)) -
        ∑ r ∈ range (h+1), coeff r (inserted d R U mark s j u (δ s+x) y))| ≤ w s^M) :
    CommonValues l w δ (column B.toBasis B₀ (inserted d R U mark)) := by
  intro M b
  filter_upwards [he (M+1) b] with D₀ hD
  filter_upwards [hD] with h hh
  have ht := hw.zero.const_mul (Panel.expense B₀)
  filter_upwards [hh,hw.pos,ht.eventually_le_const (by simp : Panel.expense B₀ * 0 < 1)]
    with s hs hw h₁ i hi x hx
  intro j
  have hp := pow_nonneg hw.le M
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hp fun y hy =>
    (pi_norm_le_iff_of_nonneg hp).mpr fun a => ?_
  rw [_root_.sub_apply,Pi.sub_apply,Real.norm_eq_abs,column_value,column_value,← mul_sub]
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  refine (Panel.outer_bound B₀ _ _ a (pow_nonneg hw.le (M+1)) ?_).trans ?_
  · intro u
    simpa only [← Finset.sum_sub_distrib] using! hs i hi x hx y hy.le u
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left hp h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
