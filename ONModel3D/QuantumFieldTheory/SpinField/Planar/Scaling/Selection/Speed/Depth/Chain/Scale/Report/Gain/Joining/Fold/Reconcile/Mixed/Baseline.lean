module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Shift

/-! At order zero a translated group has exactly the original moment, including for arbitrary unbounded coefficient functions on the finite set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Critical Filter Finset TreeJet WordJet PowerSeries Reference
open Lag.Puncture
open Lag.Puncture.Condition (Strong Moderate Rule)
open Lag.Translate (Tracks)
open Fold.Density
open scoped Classical Topology

variable {Ω : Type} [Fintype Ω] {Q : Model Ω} {k j : ℕ} {D : ℝ}
    {F : Ω → Direction}

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {S : Finset Site} {a : Site}
    {Y Z : (↥S → A) → Direction} {B : ℝ} {hb : Baseline U s (-(j:ℤ))}

local notation "Q₀" => table hb S x

open MeasureTheory Exchange.Lift
variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

omit [Nonempty A] in
theorem moved_mean (hh : Homogeneous q)
    {F G : (↥S → A) → ℝ} (h : ∀ y : Site → A, F (view S (Reference.shift a y)) = G (view S y)) :
    Meet.Mixing.mean q S F = Meet.Mixing.mean q S G := by
  let U : Detector A ℝ := ⟨S,F⟩
  let V : Detector A ℝ := ⟨S,G⟩
  let f := S.restrict («π» := fun _ : Site => A)
  have h₀ : Measurable f := Finset.measurable_restrict _
  have hf : Measurable (F ∘ f) := (measurable_of_finite F).comp h₀
  change U.read q = V.read q
  conv_lhs => rw [← hh a]
  rw [Detector.read_eq_integral,Detector.read_eq_integral]
  change (∫ x, (F ∘ f) x ∂(q.toMeasure.map (Reference.shift a))) = _
  rw [integral_map (Reference.measurable_shift a).aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall h)

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open UniqueCFT.Report (Law)

omit [Nonempty A] in
theorem bounded_of_tracks {M : ℝ} {r : ℕ} (hh : Homogeneous q)
    (he : Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := S) = Meet.Mixing.mean q S)
    (ht : Tracks a Y Z) (hy : BoundedJet (Relay.Truncate.baseline Q₀) k r M Y) :
    BoundedJet (Relay.Truncate.baseline Q₀) k r M Z := by
  have hf : (Q₀).mass (fun y => testNorm k 1 (Y y)^r) =
      (Q₀).mass (fun y => testNorm k 1 (Z y)^r) := by
    rw [TreeJet.table_mass,TreeJet.table_mass]
    exact (congrFun he _).trans ((moved_mean (a := a) hh
      (fun z => congrArg (fun v => testNorm k 1 v ^ r) (ht z))).trans (congrFun he _).symm)
  refine ⟨hy.nonneg,?_⟩
  have hy' := hy.bound
  simp only [Law.mean,Relay.Truncate.baseline,abs_of_nonneg (apply_nonneg ..)] at hy' ⊢
  exact hf.symm.trans_le hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
