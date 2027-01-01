module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Physical.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the physical row to the same inner reading as used in the formal computation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Network
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

namespace Physical

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {r δ η M K A₀ C b₀ ε ξ H : ℝ} {k : ℕ}
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {F₀ G₀ : κ → Menu (↥S → A)} {U : Set Site}

omit [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem column {i : κ} (h : (F₀ i).Bound k r ε K H)
    (hp : ∀ a, Residual Q T ((F₀ i).p a) P z m η)
    (hm : 0 < m) (hn : m ≤ n) (he : 0 ≤ η)
    (hc : prediction ((F i).val - (F₀ i).reading P z) n ≤ ξ) :
    prediction ((F i).val - T.shifted P z ((F₀ i).real Q T)) n ≤ ξ + H*(η*K) := by
  rw [← sub_add_sub_cancel _ ((F₀ i).reading P z)]
  exact (prediction_add_le ((F i).property.1.sub (F₀ i).bounded)
    ((F₀ i).bounded.sub (T.shifted_bounded P z _)) _).trans (add_le_add hc (h.column hp hm hn he))

end Physical

namespace Physical

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {r δ η M K A₀ C b₀ ε ξ H : ℝ} {k : ℕ}
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {F₀ G₀ : κ → Menu (↥S → A)} {U : Set Site}

omit [Fintype κ] in
theorem sum_recovery (hν : IsFreeBoundaryState betaChi ν) (hm : Measured P ν Q)
    (hx : R.Housed P z m) (hv : R.Uses U)
    (hg : ∀ i, ∀ a, ((G₀ i).p a).Uses Uᶜ)
    (j : κ) (f : I → ℝ) :
    entry ν G (input hx f) j - (G₀ j).row Q R f =
      ∫ σ, ((G j).val - (G₀ j).reading P z) σ * R.shifted P z f σ ∂ν.toMeasure := by
  have hy := R.shifted_bounded P z f
  rw [(G₀ j).row_eq (z := z) hν hm (hg j) hv disjoint_compl_left]
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (((G j).property.mul hy).integrable _)
    (((G₀ j).bounded.mul hy).integrable _)]
  rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Residual.enlarge (h : Residual Q T R P z m η) (he : η ≤ ξ) :
    Residual Q T R P z m ξ :=
  fun _ hh _ hf => (h _ hh _ hf).trans he

end Physical

namespace Physical

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {r δ η M K A₀ C b₀ ε ξ H : ℝ} {k : ℕ}
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {F₀ G₀ : κ → Menu (↥S → A)} {U : Set Site}

omit [Fintype κ] in
theorem align (hν : IsFreeBoundaryState betaChi ν) (hm : Measured P ν Q)
    (hd : 0 < m) (hB : 1 ≤ B)
    (hx : R.Housed P z m) (hv : R.Uses U)
    (hg : ∀ i, ∀ a, ((G₀ i).p a).Uses Uᶜ)
    (hs : Residual Q T R P z m η) (hp : ∀ y, 0 < Q.charge T y)
    (hf : ∀ i, (F₀ i).Bound k r ε K H)
    (ht : ∀ i, ∀ a, Residual Q T ((F₀ i).p a) P z m η)
    (he : 0 ≤ η) (hK : H*K ≤ M) (hη : η ≤ ξ) (hξ : δ + H*(η*K) ≤ ξ)
    (hc : ∀ i, ∀ n ≥ m, prediction ((F i).val - (F₀ i).reading P z) n ≤ δ)
    (hr : ∀ j (X : Observable) (a : ℝ), Stress.Fixed.Gap.Report.Test X a →
      DependsOn X (box m : Set Site) →
      |∫ σ, ((G j).val - (G₀ j).reading P z) σ * X σ ∂ν.toMeasure| ≤ ξ*a) :
    Aligned ν Q T R P z B m M ξ F G
      (fun i => (F₀ i).real Q T) (fun i => (G₀ i).row Q R) := by
  refine ⟨hd,hB,hx,Residual.enlarge hs hη,fun i y => ((hf i).real hp y).trans hK,
    fun i n hn => (column (hf i) (ht i) hd hn he (hc i n hn)).trans hξ,?_⟩
  intro f a _ ha i
  rw [sum_recovery hν hm hx hv hg]
  exact hr i _ a ((R.value_test P ha).comp (StatisticalMechanics.continuous_shift _).measurable)
    (hx f)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
