module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Posterior

/-! A local proxy and an extensive test may use different supports
and sets of translates. The overlap cost only uses the proxy, while
the approximation error uses the two root gradients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Fisher Erase MeasureTheory Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {U W S T V : Finset Site} {J : Finset (↥V)}
    (a d : A) (f : (↥U → A) → ℝ) (g : (↥W → A) → ℝ)
    (hf : Covers U S V) (hg : Covers W T V) {q : Letters A}

def error (q : Letters A) :=
  ∫ x, (root a d f x - root a d g x)^2 ∂q.toMeasure

theorem difference (hq : Homogeneous q) (hs : Inside U S J) (ht : Inside W T J) :
    energy (entries q V) J (toggle a d) (table f hf - table g hg) =
      J.card * error a d f g q := by
  have hu : Measurable (fun y => (root a d f y - root a d g y)^2) :=
    ((measurable_root a d f).sub (measurable_root a d g)).pow_const 2
  have hb (i : ↥V) (him : i ∈ J) :
      cost (entries q V) (toggle a d i) (table f hf - table g hg) = error a d f g q := by
    have he (x : Site → A) :
        change (toggle a d i) (table f hf - table g hg) (V.restrict x) =
          root a d f (shift i.val x) - root a d g (shift i.val x) := by
      rw [← table_change a d f hf hs i him,← table_change a d g hg ht i him]
      simp only [change,Pi.sub_apply]
      abel
    have hw := cylinder q (fun x => (change (toggle a d i) (table f hf - table g hg) x)^2)
    simp_rw [he] at hw
    have hz : q.toMeasure.map (shift i.val) = q.toMeasure :=
      congrArg ProbabilityMeasure.toMeasure (hq i.val)
    refine hw.symm.trans ?_
    rw [← integral_map (measurable_shift i.val).aemeasurable hu.aestronglyMeasurable,hz]
    rfl
  rw [energy,sum_congr rfl hb,sum_const,nsmul_eq_mul]

variable [Nonempty A] {b : ℕ} {K : Channel b A} {κ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} (Q : Sample B q) (hk : K.push q = q)

include hf in
theorem proxy (hp : Private K) (hκ : 0 < κ) (hu : κ ≤ 1) (hl : Floor K κ)
    (hq : Homogeneous q) (hs : Inside U S J) (ht : Inside W T J) :
    κ^2 / (1+κ^2) * (J.card * density a d g q) -
      J.card * error a d f g q ≤
        2 * (offsets (U ∪ K.cell)).card *
          (‖Q.embed (B.expand V (table g hg))‖^2 -
            ‖Reverse.posterior Q hk (B.expand V (table g hg))‖^2) := by
  have h := Fisher.full Q hk a d hp hl hκ hu (subset_union_right (s₁ := U))
    (local_table a d f hf subset_union_left hs) Q.positive hk (table g hg)
  rwa [difference a d f g hf hg hq hs ht,extensive a d g hg hq ht] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
