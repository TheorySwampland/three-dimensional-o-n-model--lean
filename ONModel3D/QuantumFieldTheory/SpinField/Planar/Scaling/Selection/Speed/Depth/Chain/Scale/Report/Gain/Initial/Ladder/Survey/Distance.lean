module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Duo

/-! Local changes of a report commute with private processing.
Grouping pays for the number of children once, at the width where
the report is replaced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey

open MeasureTheory StatisticalMechanics Finset
open Recovery.Letter (Sensor)
open Recovery.Layer.Match.Draw (reference variation variation_triangle)
open Recovery.Layer.Band.Tree (child grouped)
open Lookup.Single (Near)
open UniqueCFT.Report (Law)
open Carrier.Tier (coarse)
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {L : ℕ} {ε δ : ℝ}
    {P Q R : Sensor A 0 L} {X Y : Sensor B 0 L}

theorem transform (p q : Law A) (K : A → Law B) :
    variation (p.bind K) (q.bind K) ≤ variation p q := by
  unfold variation
  simp only [Law.bind_mass,Law.mean,← sum_sub_distrib,← sub_mul]
  refine (sum_le_sum (fun b _ => abs_sum_le_sum_abs _ _)).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by
    simp only [abs_mul,abs_of_pos ((K a).positive _),← mul_sum,(K a).total,mul_one]

theorem compare (p : Law A) (K J : A → Law B) :
    variation (p.bind K) (p.bind J) ≤ p.mean (fun x => variation (K x) (J x)) := by
  unfold variation
  rw [p.mean_sum _ (fun b x => |(K x).mass b - (J x).mass b|)]
  exact sum_le_sum fun b _ => by
    rw [Law.bind_mass,Law.bind_mass,← p.mean_sub]
    exact p.abs_mean_le _

theorem constant (p : Law A) (q : Law B) : p.bind (fun _ => q) = q := by
  ext
  exact p.mean_const _

theorem reverse (h : Near δ P Q) : Near δ Q P := by
  intro π i hi
  have he : Q.distance P i = P.distance Q i :=
    funext fun σ => sum_congr rfl fun a _ => abs_sub_comm _ _
  rw [he]
  exact h hi

theorem triangle (h : Near δ P Q) (h' : Near ε Q R) : Near (δ+ε) P R := by
  intro π i hi
  have hf := (P.distance_test Q i).integrable π.toMeasure
  have hg := (Q.distance_test R i).integrable π.toMeasure
  refine (integral_mono ((P.distance_test R i).integrable π.toMeasure)
    (hf.add hg) fun σ => variation_triangle _ (Q.read σ i) _).trans ?_
  rw [integral_add' hf hg]
  exact add_le_add (h hi) (h' hi)

theorem collapse (h : Near δ P Q) (K : A → Law B) :
    Near δ (coarse P K) (coarse Q K) := by
  intro π i hi
  exact (integral_mono (((coarse P K).distance_test (coarse Q K) i).integrable _)
    ((P.distance_test Q i).integrable _) fun σ => transform _ _ K).trans (h hi)

theorem group (h : Near δ P Q) (n : ℕ) :
    Near ((box n).card * δ) (grouped P n) (grouped Q n) := by
  intro π i hi
  have ht (d : ↥(box n)) (_ : d ∈ univ) :=
    (P.distance_test Q (child n i d)).integrable π.toMeasure
  refine (integral_mono (((grouped P n).distance_test (grouped Q n) i).integrable _)
    (integrable_finsetSum _ ht) fun σ => Recovery.Letter.Change.array_le
      (fun d => P.read σ (child n i d)) (fun d => Q.read σ (child n i d))).trans ?_
  rw [integral_finsetSum _ ht]
  refine (sum_le_card_nsmul _ _ δ fun d _ => h (Draw.child_region hi d)).trans_eq ?_
  rw [card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem pair (h : Near δ P Q) (h' : Near ε X Y) : Near (δ+ε) (P.pair X) (Q.pair Y) := by
  intro π i hi
  have hf := (P.distance_test Q i).integrable π.toMeasure
  have hg := (X.distance_test Y i).integrable π.toMeasure
  refine (integral_mono (((P.pair X).distance_test (Q.pair Y) i).integrable π.toMeasure)
    (hf.add hg) fun σ => Recovery.Letter.Tag.distance_pair _ _ _ _).trans ?_
  rw [integral_add' hf hg]
  exact add_le_add (h hi) (h' hi)

theorem close (h : Near δ P Q) : ∀ V, P.Close Q V δ :=
  fun _ _ _ _ hi => h (reference 0 _ hi)

theorem projects [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r : ℕ} {m : ℝ}
    (h : Near δ P Q) (hp : Sheet.Projects ν q r m ε Q) :
    Sheet.Projects ν q r m (ε+δ) P :=
  hp.map fun D => D.change h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey
end
