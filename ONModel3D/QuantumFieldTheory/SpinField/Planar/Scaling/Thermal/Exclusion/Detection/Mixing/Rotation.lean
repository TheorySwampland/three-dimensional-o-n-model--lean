module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall

/-! The internal quarter turn commutes with finite-volume resampling.
Its four-image average is contractive in the actual wall prediction norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Stress.Fixed (Observable gibbsAverage gibbsAverage_finite integral_freeCube_rotate
  prediction_smul prediction_add_le)
open Stress.Fixed.Construction (prediction_wall)
open Stress.Fixed.Construction.Displacement.Report (support)
open LayerBridge.Twist (quarter)

def rotate (X : Observable) : Observable := X ∘ turn

def orbit (X : Observable) : Observable :=
  (1/4:ℝ) • (X + rotate X + rotate (rotate X) + rotate (rotate (rotate X)))

theorem orbit_apply (X : Observable) (σ : SpinConfiguration 2) :
    orbit X σ = (X σ + X (turn σ) + X (turn (turn σ)) + X (turn (turn (turn σ)))) / 4 := by
  simp only [orbit,rotate,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem orbit_eq (X : Wall.Observable) : orbit X = ⇑(average X) :=
  funext (orbit_apply X)

variable {S : Set Site} {X : Observable} {n : ℕ}

theorem rotate_bounded (hx : IsBoundedObservable X) : IsBoundedObservable (rotate X) :=
  ⟨hx.1.comp turn.measurable,by obtain ⟨M,hM⟩ := hx.2; exact ⟨M,fun _ => hM _⟩⟩

theorem rotate_depends (hs : DependsOn X S) : DependsOn (rotate X) S :=
  fun _ _ h => hs fun x hx => congrArg (rotateSpin (XY.spinMul quarter)) (h x hx)

theorem orbit_bounded (hx : IsBoundedObservable X) : IsBoundedObservable (orbit X) := by
  have h₁ := rotate_bounded hx
  have h₂ := rotate_bounded h₁
  exact (((hx.add h₁).add h₂).add (rotate_bounded h₂)).smul _

theorem orbit_depends (hs : DependsOn X S) : DependsOn (orbit X) S := by
  intro σ τ h
  have h₁ := rotate_depends hs
  have h₂ := rotate_depends h₁
  simp only [orbit,Pi.add_apply,Pi.smul_apply,hs h,h₁ h,h₂ h,(rotate_depends h₂) h]

theorem rotate_gibbs (hX : IsBoundedObservable X) (Λ : Finset Site) (σ : SpinConfiguration 2) :
    gibbsAverage Λ (rotate X) σ = gibbsAverage Λ X (turn σ) := by
  rw [gibbsAverage_finite (rotate_bounded hX).1,gibbsAverage_finite hX.1]
  change _ = finiteExpectation betaChi Λ (XY.spinMul quarter ∘ (fun x => (σ x).val))
    (fun η => X (fillRegion Λ (rotateConfig (XY.spinMul quarter) σ) η))
  rw [rotate_expectation]
  simp only [rotate,turn,rotate_fill,Function.comp_apply]

theorem rotate_prediction (hX : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site))
    (hn : 0 < n) : prediction (rotate X) n = prediction X n := by
  rw [prediction_wall (rotate_bounded hX).1,prediction_wall hX.1]
  simp_rw [rotate_gibbs hX]
  have hh := hX.gibbsAverage (box (n - 1))
  exact integral_freeCube_rotate hh.1.abs
    (fun _ _ h => congrArg abs (support hX.1 hn hs h)) (XY.spinMul quarter)

theorem orbit_prediction (hx : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site))
    (hn : 0 < n) : prediction (orbit X) n ≤ prediction X n := by
  have h₁ := rotate_bounded hx
  have h₂ := rotate_bounded h₁
  have h₃ := rotate_bounded h₂
  have e₁ := rotate_prediction hx hs hn
  have e₂ := rotate_prediction h₁ (rotate_depends hs) hn
  have e₃ := rotate_prediction h₂ (rotate_depends (rotate_depends hs)) hn
  rw [orbit,prediction_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  linarith only [prediction_add_le ((hx.add h₁).add h₂) h₃ n,
    prediction_add_le (hx.add h₁) h₂ n,prediction_add_le hx h₁ n,e₁,e₂,e₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
