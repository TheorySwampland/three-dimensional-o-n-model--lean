module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Rotor
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Radius
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Defect

/-! Angular moments after conditioning, with the endpoint radius restored
using one-site monotonicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram
open LeeYang (mean)
open FixedCenter.Large.Plane
open FixedCenter.Large.Lift (ramp)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)

theorem continuous_read (p : XY.Charge V) :
    Continuous (fun σ => (conditional A hf σ).read p) := by
  have h : Continuous fun z => XY.re (p z) := XY.continuous_re.comp (map_continuous p)
  have hc := continuous_bracket (a := A.i) (b := A.j) (u := A.u) (v := A.v)
    (J := A.J) (h := f) (F := fun _ z => XY.re (p z)) (h.comp continuous_snd)
  simp only [bracket_character] at hc
  exact hc

theorem continuous_moment (x : V) (k : ℕ) :
    Continuous (fun σ => (conditional A hf σ).moment x k) :=
  continuous_read A hf _

theorem continuous_mixed (x y : V) :
    Continuous (fun σ => (conditional A hf σ).mixed x y) :=
  continuous_read A hf _

theorem moment_increasing (x : V) (k : ℕ) (σ τ : V → Spin N)
    (h : ∀ y, radius A.i A.j (σ y) ≤ radius A.i A.j (τ y)) :
    (conditional A hf σ).moment x k ≤ (conditional A hf τ).moment x k := by
  unfold Rotor.moment Rotor.read
  rw [XY.fourier_eq, XY.fourier_eq]
  refine XY.comparison _ (conditional A hf σ).rate_nonneg (fun e => ?_) 1 _ 1
  cases e with
  | inl e =>
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (h _) (h _) (radius_nonneg _) (radius_nonneg _)) (A.ferro e)
  | inr y => exact mul_le_mul_of_nonneg_left (h y) (hf y).1

theorem mean_conditional (l : List V) :
    mean (A.action f) (fun σ =>
        (l.map fun x => radius A.i A.j (σ x)).prod *
          (conditional A hf σ).read (l.map XY.evaluation).prod) =
      mean (A.action f) (Probe.charge A.i A.j l) := by
  have hc := disintegrate (u := A.u) (v := A.v) (J := A.J) (f := f) (W := A.w)
    A.ij (fun x => ⟨A.free_i x, A.free_j x⟩) (continuous_charges A.i A.j l)
  simp only [bracket_charge] at hc
  exact hc

theorem mean_moment (x : V) (k : ℕ) :
    mean (A.action f) (fun σ => radius A.i A.j (σ x) ^ k * (conditional A hf σ).moment x k) =
      mean (A.action f) (fun σ =>
        ((((σ x).val A.i : ℂ) + Complex.I * (σ x).val A.j) ^ k).re) := by
  have h := mean_conditional A hf (List.replicate k x)
  simp only [List.map_replicate, List.prod_replicate] at h
  refine h.trans (congrArg (mean _) (funext fun σ => ?_))
  simp only [Probe.charge, List.map_replicate, List.prod_replicate]

theorem mean_moment_le {p : ℝ} (hp : p ≤ ∫ s, ramp (radius A.i A.j s) ∂sphereLaw N)
    (x : V) (k : ℕ) :
    p / Real.exp (2 * |6 * D| + 4) *
        mean (A.action f) (fun σ => (conditional A hf σ).moment x k) ≤
      2 ^ k * (A.m f x) ^ k := by
  refine (keep_power A hf x hp (continuous_moment A hf x k)
    (fun σ => (conditional A hf σ).read_nonneg _) (moment_increasing A hf x k) k).trans ?_
  rw [mean_moment]
  exact mul_le_mul_of_nonneg_left (Probe.frame_charge_le A (fun x => (hf x).1) x k) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
