module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Embed
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Mixed thermal and magnetic words on arbitrary finite sets. The
thermal labels are selected by the predicate q. Both choices of the
actual magnetic source use this representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Critical Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition (wick Series power)

variable {I : Type} [Fintype I] [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K l : ℕ} {x : I → LatticeBond} {A : Finset I} {z : I}
  {q : I → Prop} [DecidablePred q] {flag : Bool} {j : Fin 2}

def cluster (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : I → LatticeBond) (q : I → Prop) [DecidablePred q]
    (flag : Bool) (j : Fin 2) (A : Finset I) : Observable := fun σ =>
  corrected ν T M R K x (A.filter q) σ *
    ∏ i ∈ A, if q i then 1 else leg ν R flag j (x i) σ

def body (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : I → LatticeBond) (q : I → Prop) [DecidablePred q]
    (flag : Bool) (j : Fin 2) (A : Finset I) (z : I) : Observable :=
  observe (x z).1 (cluster ν T M R K x q flag j A)

omit [Fintype I] in
theorem cluster_empty (σ : SpinConfiguration 2) :
    cluster ν T M R K x q flag j ∅ σ = 1 := by
  simp [cluster,corrected,wick,Series.mul_empty,power]

omit [Fintype I] in
theorem continuous_cluster (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : I → LatticeBond) (q : I → Prop) [DecidablePred q]
    (flag : Bool) (j : Fin 2) (A : Finset I) :
    Continuous (cluster ν T M R K x q flag j A) := by
  refine (continuous_corrected _ _ _ _ _ _ _).mul (continuous_finsetProd _ fun i _ => ?_)
  split_ifs
  · exact continuous_const
  · exact continuous_leg _ _ _ _ _

omit [Fintype I] in
theorem body_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : I → LatticeBond) (q : I → Prop) [DecidablePred q]
    (flag : Bool) (j : Fin 2) (A : Finset I) (z : I) :
    IsBoundedObservable (body ν T M R K x q flag j A z) :=
  (IsBoundedObservable.of_continuous (continuous_cluster ..)).translate _

omit [Fintype I] [DecidableEq I] in
theorem site_inside {i : I} (h : gap (x i) (x z) ≤ l) :
    -(x z).1 + (x i).1 ∈ box l := by
  rw [mem_box_norm,← sub_eq_neg_add]
  unfold gap at h
  linarith

theorem body_depends (h : ∀ i ∈ A, gap (x i) (x z) ≤ l) :
    DependsOn (body ν T M R K x q flag j A z) (box l : Set Site) := by
  intro σ τ he
  have ht := Induction.thermal_depends (ν := ν) (T := T) (M := M) (R := R)
    (K := K) (A := A.filter q) (z := z) (x := x) (m := l)
    (fun i hi => h i (mem_filter.mp hi).1) he
  change corrected ν T M R K x (A.filter q) (shift (-(x z).1) σ) *
    (∏ i ∈ A, if q i then 1 else leg ν R flag j (x i) (shift (-(x z).1) σ)) =
    corrected ν T M R K x (A.filter q) (shift (-(x z).1) τ) *
    (∏ i ∈ A, if q i then 1 else leg ν R flag j (x i) (shift (-(x z).1) τ))
  refine congrArg₂ (· * ·) ht (prod_congr rfl fun i hi => ?_)
  simp only [leg,shift,he _ (site_inside (h i hi))]

omit [Fintype I] in
theorem corrected_invariant (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (σ τ : SpinConfiguration 2) (he : ∀ i, (τ i).val = O (σ i).val) :
    corrected ν T M R K x A τ = corrected ν T M R K x A σ := by
  unfold corrected wick
  refine Series.mul_congr (fun S _ => prod_congr rfl fun i _ => ?_) fun _ _ => rfl
  simp only [thermal,bondValue_apply,he,O.inner_map_map]

theorem scalar (h : ∀ i ∈ A, gap (x i) (x z) ≤ l) :
    IsScalarProbe (observe (x z).1 (corrected ν T M R K x A)) := by
  refine ⟨(IsBoundedObservable.of_continuous (continuous_corrected ..)).translate _,
    ⟨l,Induction.thermal_depends h⟩,fun O σ τ he => ?_⟩
  exact corrected_invariant O _ _ fun i => he (-(x z).1 + i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
