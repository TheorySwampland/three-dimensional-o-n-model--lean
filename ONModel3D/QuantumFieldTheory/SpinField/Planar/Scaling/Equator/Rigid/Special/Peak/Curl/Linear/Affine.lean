module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Face

/-! Subtract the two Taylor corrections only after transferring the
entire nonlinear response to the large free cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Change
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open Selection.Network.Eliminate.Origin.Cap.Law (scales reach_fits)
open Filter
open Mesh.Root (Nets)
open Real (exp)
open Score (assemble)
open Stokes (linearArray correctionArray)

variable {ν : Grid.Law} {α κ A D β P K c₀ C₀ ρ : ℝ} {k : ℕ}

theorem affine (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform 0 ν W k D β P)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c₀ C₀)
    (hK : 0 < K) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      ∀ {r : ℕ} {B : Stokes.Potential}, 16*n ≤ r → Supported B 2 →
        (∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (B i j) y‖ ≤ K) →
        let X := assemble n (linearArray ν W (Grid.heights k D) k A B h n)
        IsBoundedObservable X ∧ prediction X r ≤ C * h^ε := by
  let H := Grid.heights k D
  have h₀ := (zero_lt_one.trans hA).le
  obtain ⟨ε,hε,C,hC,hcorr⟩ := corrections hν W H hk hp h₀ (by positivity : 0 < 6*K)
  refine ⟨min 1 ε,lt_min one_pos hε,2+C,by positivity,?_⟩
  filter_upwards [Score.full_prediction hν W hk hc hr hp hA hsize hβ hP hu hc₀ hC₀ hρ hv hK,
    hcorr,scales hp h₀] with n hf hg s h r B hw ho ha
  let F := Stokes.full ν W H k n h (depth A h) B
  let Y := correctionArray ν W H k A B Flux.quadratic h n +
    correctionArray ν W H k A B Flux.remainder h n
  let X := linearArray ν W H k A B h n
  have hh : 0 < h := s.spacing
  have h₁ : h ≤ 1 := reportScale_le_one ..
  have hreg := Stokes.regular B hK (fun i j => ha i j 3 (by decide))
    (fun i j => ha i j 4 le_rfl)
  have he : F = X + Y := funext fun x => (Stokes.full_expansion s hν W H hk hreg x).trans
    (add_assoc ..)
  have he' : assemble n X = assemble n F - assemble n Y := by
    rw [he,Score.assemble_add,add_sub_cancel_right]
  have hb := Score.assemble_bounded (F := F) (fun x => (Score.full_local hν W H hk s hK ha x).1) n
  obtain ⟨hy,hg'⟩ := hg hw hreg
  change IsBoundedObservable (assemble n X) ∧ prediction (assemble n X) r ≤ (2+C) * h^(min 1 ε)
  rw [he',add_mul]
  refine ⟨hb.sub hy,(predict_sub hb hy r).trans (add_le_add ((hf hw ho ha).trans ?_)
    (hg'.trans ?_))⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hh h₁ (min_le_left 1 ε)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh h₁ (min_le_right _ _)) hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear
