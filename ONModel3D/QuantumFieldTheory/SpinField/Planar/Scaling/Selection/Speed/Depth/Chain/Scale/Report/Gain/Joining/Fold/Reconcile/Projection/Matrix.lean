module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fold
import Mathlib.Analysis.Analytic.Constructions

/-! The diagonal series of a finite operator respects composition. Local
invertibility of the real Gram operator gives both orders of the inverse
relation over the full power series ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open scoped Classical Topology Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type}

variable [Fintype κ] {A D : X → (κ → ℝ) →L[ℝ] κ → ℝ}

def capture (A : X → (κ → ℝ) →L[ℝ] κ → ℝ) (x : X) : Matrix κ κ (PowerSeries ℝ) :=
  Matrix.of fun i j => jet (fun z => Flow.entry i j (A z)) x

theorem capture_mul (hA : AnalyticAt ℝ A 0) (hD : AnalyticAt ℝ D 0) (x : X) :
    capture (fun z => A z * D z) x = capture A x * capture D x := by
  ext i j : 1
  have ha (i k) : AnalyticAt ℝ (fun z => Flow.entry i k (A z)) 0 :=
    ((Flow.entry i k).analyticAt _).comp hA
  have hd (k j) : AnalyticAt ℝ (fun z => Flow.entry k j (D z)) 0 :=
    ((Flow.entry k j).analyticAt _).comp hD
  simp only [capture,Matrix.mul_apply,Matrix.of_apply,ContinuousLinearMap.mul_def,Flow.entry_comp]
  rw [jet_sum (F := fun k z => Flow.entry i k (A z) * Flow.entry k j (D z))
    (fun k => (ha i k).mul (hd k j))]
  exact sum_congr rfl fun k _ => jet_mul (ha i k) (hd k j) x

theorem capture_one (h : ∀ᶠ z in 𝓝 0, A z = 1) (x : X) : capture A x = 1 := by
  ext i j : 1
  have he : (fun z => Flow.entry i j (A z)) =ᶠ[𝓝 0]
      fun _ => if i = j then (1 : ℝ) else 0 := by
    filter_upwards [h] with z hz
    rw [hz,Flow.entry_apply]
    simp only [one_apply_eq_self,Pi.single_apply]
  rw [capture,Matrix.of_apply,jet_congr he,jet_const,Matrix.one_apply]
  split <;> simp

theorem capture_inverse (hA : AnalyticAt ℝ A 0) (h : IsUnit (A 0)) (x : X) :
    capture A x * capture (fun z => (A z)⁻¹ʳ) x = 1 ∧
    capture (fun z => (A z)⁻¹ʳ) x * capture A x = 1 := by
  have hi : AnalyticAt ℝ Ring.inverse (A 0) := by
    obtain ⟨u,hu⟩ := h
    exact hu ▸ analyticAt_inverse u
  have hd : AnalyticAt ℝ (fun z => (A z)⁻¹ʳ) 0 := hi.comp hA
  have hu : ∀ᶠ z in 𝓝 0, IsUnit (A z) := hA.continuousAt.eventually (Units.isOpen.mem_nhds h)
  rw [← capture_mul hA hd,← capture_mul hd hA]
  exact ⟨capture_one (hu.mono fun _ hz => Ring.mul_inverse_cancel _ hz) x,
    capture_one (hu.mono fun _ hz => Ring.inverse_mul_cancel _ hz) x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
