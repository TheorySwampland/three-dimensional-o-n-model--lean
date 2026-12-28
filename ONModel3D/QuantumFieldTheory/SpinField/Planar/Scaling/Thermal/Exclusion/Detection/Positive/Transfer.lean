module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Resolution
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
import ONModel3D.StatisticalMechanics.Stiffness.Cut.Predict.Rotation

/-! Iteration of one true conditional expectation on the free
critical lattice. The Markov property propagates a single wall
reading to every more distant reflection plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open CenterPlane (observed observed_mono observed_le)
open NonGaussian (betaChi)
open Stiffness.Markov (level given_upper integral_mirror_sq
  reindex condExp_reindex stronglyMeasurable_of_dependsOn)
open Wall (Observable vacuum)
open Mixing (reflection)

namespace Transfer

abbrev law := XY.freeState betaChi

theorem phase : Stiffness.IsPhase betaChi law := by
  have hs := NonGaussian.Threshold.state_at_chi
  exact ⟨hs.stationary,hs.gibbs,by
    rw [magnetization_free NonGaussian.Threshold.free_at_chi,norm_zero,hs.zero]⟩

abbrev plane (p : ℕ) := level 2 (p:ℤ)

def move (p : ℕ) : Equiv.Perm Site := Equiv.addLeft (Pi.single 2 (p:ℤ))

theorem preserving (p : ℕ) :
    MeasurePreserving (reindex (N := 2) (move p)) vacuum vacuum :=
  phase.stationary _

def atPlane (p : ℕ) (f : SpinConfiguration 2 → ℝ) :=
  fun σ => f (reindex (move p) σ)

theorem compose (p : ℕ) (f : SpinConfiguration 2 → ℝ) :
    atPlane p (atPlane 1 f) = atPlane (p+1) f := by
  funext σ
  refine congrArg f (funext fun x => congrArg σ ?_)
  change Pi.single 2 (p:ℤ) + (Pi.single 2 (↑(1:ℕ) : ℤ) + x) =
    Pi.single 2 (↑(p+1) : ℤ) + x
  rw [← add_assoc,← Pi.single_add,Nat.cast_add]

theorem square_move (p : ℕ) (f : SpinConfiguration 2 → ℝ) :
    (∫ σ, atPlane p f σ ^ 2 ∂vacuum) = ∫ σ, f σ ^ 2 ∂vacuum := by
  have hm : MeasurableEmbedding (reindex (N := 2) (move p)) :=
    (reindex (move p)).continuous.measurableEmbedding
      (Function.LeftInverse.injective (Stiffness.Markov.reindex_symm (move p)))
  exact (preserving p).integral_comp hm (fun σ => f σ ^ 2)

theorem advance {p : ℕ} {f g : SpinConfiguration 2 → ℝ}
    (hf : Integrable f vacuum) (hg : Stiffness.Markov.given law (plane 1) f =ᵐ[vacuum] atPlane 1 g) :
    Stiffness.Markov.given law (plane (p+1)) (atPlane p f) =ᵐ[vacuum] atPlane (p+1) g := by
  have he (x : Site) : move p x ∈ plane (p+1) ↔ x ∈ plane 1 := by
    change move p x 2 = (↑(p+1) : ℤ) ↔ x 2 = (↑(1:ℕ) : ℤ)
    rw [show move p x 2 = (p:ℤ) + x 2 by simp [move]]
    omega
  rw [← compose]
  exact (condExp_reindex _ (preserving p) he hf).trans
    ((preserving p).quasiMeasurePreserving.ae hg)

theorem forward {p : ℕ} {X : Observable}
    (hX : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ))) :
    Stiffness.Markov.given law (plane (p+1)) X =ᵐ[vacuum]
      Stiffness.Markov.given law (plane (p+1)) (Stiffness.Markov.given law (plane p) X) := by
  have ht : plane (p+1) ⊆ Stiffness.Markov.upper 2 (p:ℤ) := by
    intro x hx
    change x 2 = (↑(p+1) : ℤ) at hx
    change (p:ℤ) ≤ x 2
    omega
  have h := given_upper NonGaussian.Threshold.betaChi_pos phase 2 (p:ℤ)
    (Wall.integrable X) (stronglyMeasurable_of_dependsOn hX)
  exact (condExp_condExp_of_le (observed_mono ht) (observed_le 2 _)).symm.trans
    (condExp_congr_ae h)

theorem mirror {p : ℕ} {X : Observable} (hX : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ))) :
    reflection X X p = ∫ σ, Stiffness.Markov.given law (plane p) X σ ^ 2 ∂vacuum := by
  have hF : MemLp X 2 vacuum :=
    MemLp.of_bound X.continuous.aestronglyMeasurable ‖X‖ (.of_forall X.norm_coe_le_norm)
  refine Eq.trans ?_ (integral_mirror_sq NonGaussian.Threshold.betaChi_pos phase hF
    (stronglyMeasurable_of_dependsOn hX))
  exact integral_congr_ae (.of_forall fun _ => mul_comm ..)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : H →L[ℝ] H}

/-- Only the one-step conditional law is read here. -/
structure Plane (L : H →L[ℝ] H) where
  value : H → SpinConfiguration 2 → ℝ
  mem : ∀ x, MemLp (value x) 2 vacuum
  norm : ∀ x, (∫ σ, value x σ ^ 2 ∂vacuum) = ‖x‖ ^ 2
  step : ∀ x, Stiffness.Markov.given law (plane 1) (value x) =ᵐ[vacuum] atPlane 1 (value (L x))

theorem Plane.contraction (A : Plane L) : ‖L‖ ≤ 1 := by
  refine L.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← A.norm,← A.norm,← square_move 1 (A.value (L x))]
  refine Eq.trans_le (integral_congr_ae ?_) (Stiffness.Cut.integral_condExp_sq_le
    (ν := law) (A.mem x) (plane 1))
  filter_upwards [A.step x] with σ he
  rw [he]

theorem Plane.propagate (A : Plane L) {X : Observable} {x : H} {n : ℕ}
    (hx : DependsOn X (Stiffness.Markov.lower 2 (n:ℤ)))
    (h : Stiffness.Markov.given law (plane n) X =ᵐ[vacuum] atPlane n (A.value ((L^n) x)))
    {p : ℕ} (hp : n ≤ p) :
    reflection X X p = ‖(L ^ p) x‖^2 := by
  have h₁ {k : ℕ} (hk : n ≤ k) : DependsOn X (Stiffness.Markov.lower 2 (k:ℤ)) := by
    intro σ τ he
    refine hx (fun z hz => he z ?_)
    exact le_trans (show z 2 ≤ (n:ℤ) from hz) (Int.ofNat_le.mpr hk)
  have h₂ : Stiffness.Markov.given law (plane p) X =ᵐ[vacuum] atPlane p (A.value ((L^p) x)) := by
    induction p, hp using Nat.le_induction with
    | base => exact h
    | succ p hp ih =>
      have h₃ := advance (p := p) ((A.mem ((L^p) x)).integrable one_le_two)
        (A.step ((L^p) x))
      rw [pow_succ']
      exact (forward (h₁ hp)).trans ((condExp_congr_ae ih).trans h₃)
  rw [mirror (h₁ hp),← A.norm,← square_move p (A.value ((L^p) x))]
  refine integral_congr_ae ?_
  filter_upwards [h₂] with σ he
  rw [he]

end Transfer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
