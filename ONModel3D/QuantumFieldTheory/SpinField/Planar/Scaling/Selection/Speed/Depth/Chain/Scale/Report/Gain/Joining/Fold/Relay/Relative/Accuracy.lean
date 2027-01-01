module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Separate real template recovery from the error incurred by advancing a report through a ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Filter Finset Real WordJet PowerSeries Network TreeJet TreeJet.Physical
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {δ η M K A₀ C b₀ D q : ℝ}


variable {F₀ G₀ : κ → Menu (↥S → A)} {U : Set Site}
    {r ε H ξ : ℝ} {k : ℕ}

structure Accuracy (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (z : Site)
    (F : κ → Test m) (G : κ → Outer) (F₀ G₀ : κ → Menu (↥S → A)) (δ : ℝ) : Prop where
  positive : 0 ≤ δ
  core : ∀ i, ∀ n ≥ m, prediction ((F i).val - (F₀ i).reading P z) n ≤ δ
  shell : ∀ j (X : Observable), IsBoundedObservable X → DependsOn X (box m : Set Site) →
    |∫ σ, ((G j).val - (G₀ j).reading P z) σ * X σ ∂ν.toMeasure| ≤ δ*prediction X m

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    (h : Accuracy ν P z F G F₀ G₀ δ)

include h

omit [Fintype κ] in
theorem Accuracy.matching (hν : IsFreeBoundaryState betaChi ν) (hm : Measured P ν Q)
    (hd : 0 < m) (hB : 1 ≤ B)
    (hx : R.Housed P z m) (hv : R.Uses U)
    (hg : ∀ i, ∀ a, ((G₀ i).p a).Uses Uᶜ)
    (hs : Residual Q T R P z m η) (hp : ∀ y, 0 < Q.charge T y)
    (hf : ∀ i, (F₀ i).Bound k r ε K H)
    (ht : ∀ i, ∀ a, Residual Q T ((F₀ i).p a) P z m η)
    (he : 0 ≤ η) (hK : H*K ≤ M) (hδ : δ ≤ ξ) (hξ : δ + H*(η*K) ≤ ξ) :
    Matched ν Q T R P z B m M ξ η F G
      (fun i => (F₀ i).real Q T) (fun i => (G₀ i).row Q R) := by
  refine ⟨hd,hB,hx,hs,fun i y => ((hf i).real hp y).trans hK,
    fun i n hn => (column (hf i) (ht i) hd hn he (h.core i n hn)).trans hξ,?_⟩
  intro f i
  rw [sum_recovery hν hm hx hv hg]
  exact (h.shell i _ (R.shifted_bounded P z f) (hx f)).trans
    (mul_le_mul_of_nonneg_right hδ (prediction_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
