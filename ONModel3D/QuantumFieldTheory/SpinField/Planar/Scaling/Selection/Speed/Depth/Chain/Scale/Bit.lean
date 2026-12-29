module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column

/-! The masked block rule only reads the two transmitted bits of
each fine letter. Once a step has been taken, the part of the entrance
law that only affects the other letters has no effect on the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Critical MeasureTheory Reference
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

theorem push_of_marginal {Ω : Type*} [MeasurableSpace Ω]
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {b : ℕ}
    (K : Channel b (A × Tag.Bits)) (a₀ : A) (μ : ProbabilityMeasure Ω)
    (P Q : Reference.Sensor Ω (A × Tag.Bits))
    (hK : ∀ x y : ↥K.cell → A × Tag.Bits, (∀ j, (x j).2 = (y j).2) → K.rule x = K.rule y)
    (hPQ : ∀ ω i, Tag.marginal (P.read ω i) = Tag.marginal (Q.read ω i)) :
    K.push (P.draw μ) = K.push (Q.draw μ) := by
  apply entries_injective
  funext s a
  let T (y : ↥(K.support s) → A × Tag.Bits) := (K.block s y).mass a
  let F (y : ↥(K.support s) → Tag.Bits) := T (fun i => (a₀,y i))
  have hT (y : ↥(K.support s) → A × Tag.Bits) : T y = F (fun i => (y i).2) := by
    simp only [T,F,Channel.block,Law.array]
    refine Finset.prod_congr rfl fun i _ => congrArg (fun p : Law (A × Tag.Bits) => p.mass (a i)) ?_
    exact hK _ _ fun _ => rfl
  have hintegral (U : Reference.Sensor Ω (A × Tag.Bits)) :
      entries (K.push (U.draw μ)) s a =
        ∫ ω, (Law.array fun i : ↥(K.support s) => U.read ω i.val).mean T ∂μ.toMeasure := by
    have hi (y : ↥(K.support s) → A × Tag.Bits) :
        Integrable (fun ω => ∏ i : ↥(K.support s), (U.read ω i.val).mass (y i)) μ.toMeasure := by
      refine (integrable_const (1:ℝ)).mono'
        (Finset.measurable_prod _ fun i _ => U.measurable i.val (y i)).aestronglyMeasurable
        (.of_forall fun ω => ?_)
      let L := Law.array fun i : ↥(K.support s) => U.read ω i.val
      change ‖L.mass y‖ ≤ 1
      rw [Real.norm_of_nonneg (L.positive y).le]
      exact L.le_one y
    rw [K.update]
    change (∑ y, entries (U.draw μ) (K.support s) y * T y) = _
    simp only [Reference.Sensor.draw_entries,Law.mean,Law.array]
    rw [integral_finsetSum _ fun y _ => (hi y).mul_const (T y)]
    simp only [integral_mul_const]
  rw [hintegral,hintegral]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have hmean (U : Reference.Sensor Ω (A × Tag.Bits)) :
      (Law.array fun i : ↥(K.support s) => U.read ω i.val).mean T =
        (Law.array fun i : ↥(K.support s) => Tag.marginal (U.read ω i.val)).mean F := by
    rw [show T = (fun y => F (fun i => (y i).2)) from funext hT]
    exact Tag.array_mean (fun i : ↥(K.support s) => U.read ω i.val) F
  simp only [hmean,hPQ]

variable {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
  {q r : ℕ}

theorem push_reader_eq (ψ : RealTest) (f : Piece.Row q r → RealTest)
    (R R' : Tag.Vector (Piece.Row q r) → Law A)
    (hR : ∀ a, Continuous (fun x => (R x).mass a))
    (hR' : ∀ a, Continuous (fun x => (R' x).mass a))
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (μ : FieldLaw 2) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let U := Vector.reader (Tag.tests ψ f) (Tag.channel e R freq)
      (Tag.channel_continuous e R freq hR)
    let U' := Vector.reader (Tag.tests ψ f) (Tag.channel e R' freq)
      (Tag.channel_continuous e R' freq hR')
    K.push (U.sensor.draw μ) = K.push (U'.sensor.draw μ) := by
  intro K U U'
  refine push_of_marginal K (Classical.choice (R 0).nonempty) μ U.sensor U'.sensor ?_ ?_
  · intro x y h
    let a₀ := Classical.choice (Tag.channel e R freq 0).nonempty
    have hpad (j : ↥(box m)) :
        (Tagged.Omit.pad a₀ x j).2 = (Tagged.Omit.pad a₀ y j).2 := by
      by_cases hj : j.val = 0
      · simp only [Tagged.Omit.pad,hj,dite_eq_left]
      · simp only [Tagged.Omit.pad,dite_eq_right hj]
        exact h _
    change Mask.update ψ f R e freq g m z t 0 (Tagged.Omit.pad a₀ x) =
      Mask.update ψ f R e freq g m z t 0 (Tagged.Omit.pad a₀ y)
    unfold Mask.update Draw.step
    refine congrArg _ (funext fun i => ?_)
    simp only [Draw.signals,Draw.reading,Draw.sample,Tag.mark,hpad]
  · intro ω i
    simp only [U,U',Reader.sensor,Vector.reader,Tag.channel,Tag.marginal_response]

theorem iterate_reader_eq (ψ : RealTest) (f : Piece.Row q r → RealTest)
    (R R' : Tag.Vector (Piece.Row q r) → Law A)
    (hR : ∀ a, Continuous (fun x => (R x).mass a))
    (hR' : ∀ a, Continuous (fun x => (R' x).mass a))
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (μ : FieldLaw 2)
    {k : ℕ} (hk : 0 < k) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let U := Vector.reader (Tag.tests ψ f) (Tag.channel e R freq)
      (Tag.channel_continuous e R freq hR)
    let U' := Vector.reader (Tag.tests ψ f) (Tag.channel e R' freq)
      (Tag.channel_continuous e R' freq hR')
    K.push^[k] (U.sensor.draw μ) = K.push^[k] (U'.sensor.draw μ) := by
  intro K U U'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Function.iterate_succ_apply]
  exact congrArg (K.push^[j]) (push_reader_eq ψ f R R' hR hR' e freq g m z t μ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
