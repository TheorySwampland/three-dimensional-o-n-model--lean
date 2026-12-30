module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Rebuild
import Mathlib.Tactic.Linarith

/-! A mixed-report separation estimate pays the difference between the true and truncated conditional laws of one fine symbol. The only alphabet factor counts its possible values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter MeasureTheory StatisticalMechanics Reference
open NonGaussian (betaChi)
open Carrier.Tier (coarse duo Masks)
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band (domain)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

private theorem average_sub {I : Type} [Fintype I] (p : Law I) (x y : ℝ) (g : I → ℝ) :
    (∑ i, p.mass i * ((x - g i) * y)) = (x - ∑ i, p.mass i * g i) * y := by
  calc
    _ = (∑ i, p.mass i * (x-g i)) * y := by simp_rw [sum_mul,mul_assoc]
    _ = _ := by simp only [mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul]

variable {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] {ν : ProbabilityMeasure Ω}
    {N n L : ℕ} {Q : Sensor (A × B) 0 L} {E : ℝ}

/-- Test the centered bit against the reports and any exterior information. -/
def Splits (ν : ProbabilityMeasure Ω) (Q : Sensor (A × B) 0 L) (p : Law A)
    (n : ℕ) (E : ℝ) : Prop :=
  ∀ (U : Set Site) (N : ℕ) (hn : box n ⊆ box N) (b : A),
    ∃ k : Word (A × B) n → ℝ, ∀ H : Word (A × B) n → Full A B N → ℝ,
      (∀ η z, |H η z| ≤ 1) →
      (∀ η, ReadsOn (fun j : ↥(box N) => ¬ j.val ∈ (domain n : Set Site)) (H η)) →
      |∑ z, Ladder.joint Q (coin p U) ν z *
        ((test b z - k (Ladder.report hn z)) * H (Ladder.report hn z) z)| ≤ E

variable [Nonempty A] [Nonempty B]

omit [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] in
private theorem regenerate_mean {U S : Finset Site} {i : Site}
    (hw : window n i ⊆ S) (h : Inside S i N) (hn : box n ⊆ box N)
    (b : A) (p : Law A) (k : Word (A × B) n → ℝ) (φ : Pattern (A × B) S → ℝ)
    (z : Word (A × B) N) :
    (∑ w, (tape p N).mass w *
      ((test b (toss (offset i U) z w) - k (Ladder.report hn (toss (offset i U) z w))) *
        φ (rebuild h U (Ladder.report hn (toss (offset i U) z w)) (toss (offset i U) z w)))) =
    (((if symbol i (crop h z) = b then 1 else 0) -
      ∑ w, (tape p N).mass w * k (regenerate hw hn U
        (nearby (window n i) (shown U (crop h z))) w)) * φ (shown U (crop h z))) := by
  simp_rw [test_toss h (hw (window_self n i)),rebuild_toss,regenerate_toss]
  exact average_sub (tape p N) _ _ (fun w => k (Ladder.report hn (toss (offset i U) z w)))

theorem Splits.predictor {p : Law A} (he : Splits ν Q p n E)
    (hp : Homogeneous (signalLaw ν Q)) (S U : Finset Site) (i : Site) (hw : window n i ⊆ S)
    (b : A) : ∃ k : Pattern (A × B) S → ℝ,
      Predicts univ (entries (signalLaw ν Q) S) (shown U) (symbol i) b (k ∘ nearby (window n i)) E := by
  obtain ⟨N,hn,h⟩ := inside_box S i n
  obtain ⟨k,hk⟩ := he (offset i U) N hn b
  let g := fun y => ∑ w, (tape p N).mass w * k (regenerate hw hn U y w)
  refine ⟨g,fun φ hφ => ?_⟩
  have hx := hk (fun η z => φ (rebuild h U η z)) (fun _ _ => hφ _)
    (fun η => exterior h U η φ)
  rw [draw_sum] at hx
  let F := fun x : Pattern (A × B) S =>
    ((if symbol i x = b then (1:ℝ) else 0) - g (nearby (window n i) (shown U x))) * φ (shown U x)
  change |∑ x, entries (signalLaw ν Q) S x * F x| ≤ E
  rw [← moved_sum hp h F]
  refine le_trans ?_ hx
  exact le_of_eq (congrArg abs (sum_congr rfl fun z _ =>
    congrArg (entries (signalLaw ν Q) (box N) z * ·)
      (regenerate_mean (U := U) hw h hn b p k φ z).symm))

theorem Splits.fees {p : Law A} (he : Splits ν Q p n E)
    (hp : Homogeneous (signalLaw ν Q)) : Fees (signalLaw ν Q) n (Fintype.card A * (2*E)) := by
  intro S U i _ _ hw
  exact cost_le (fun _ _ => strict_signal ν Q _ _) (he.predictor hp S U i hw)

/-- Uniformity in the two finite alphabets leaves just the size of the new symbol. -/
def Screening (ν : ProbabilityMeasure Ω) (η : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty A] [Nonempty B]
    {L : ℕ} (P : Sensor A 0 L) (K : A → Law B), Repeated L P.read →
    Masks P (coarse P K) η → Fees (signalLaw ν (duo P K)) n (Fintype.card A * (2*E))

theorem screening (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C a : ℝ, 0 < δ ∧ 0 < C ∧ 0 < a ∧
      ∀ {η : ℝ}, η ≤ δ → ∀ n : ℕ, 16 ≤ n →
        Screening ν η n (C*(1+(n:ℝ))^2*Real.exp (-(a*(n:ℝ)))) := by
  obtain ⟨δ,C,a,hδ,hC,ha,hs⟩ := Ladder.separation hν
  refine ⟨δ,C,a,hδ,hC,ha,?_⟩
  intro η hη n hn A B _ _ _ _ _ _ _ _ L P K hr hm
  let p := P.read PhaseDiagram.XY.aligned 0
  refine Splits.fees (p := p) ?_ (stationary hν (duo_repeated hr K))
  intro U N hb b
  have hu := coin_small p U P K hm
  have h₀ : (Ladder.through (duo P K) (coin p U)).Small n (domain n) δ :=
    fun v hv => (hu n (by omega) v hv).trans hη
  refine ⟨Ladder.guess (N := N) (duo P K) (coin p U) ν (test b),fun H hH hR => ?_⟩
  have ht (z : Full A B N) : |test b z| ≤ 1 := by unfold test; split <;> simp
  simpa only [Nat.cast_zero,sub_zero] using hs (duo P K) (coin p U) hb
    (show 0+16 ≤ n from hn) h₀ (test b) H ht (test_inner b) hH hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
