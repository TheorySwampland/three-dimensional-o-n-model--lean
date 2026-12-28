module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Outward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Cluster

/-! Identifying the channel of the genuine lattice observable.
The pure thermal product is centered by the full critical cumulants.
The single-spin product factors through a scalar, in the same box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Critical Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed
open NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (boxDensity)

variable {I : Type} [Fintype I] [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K l : ℕ} {x : I → LatticeBond} {A : Finset I} {z : I}
  {q : I → Prop} [DecidablePred q] {flag : Bool} {j : Fin 2}

omit [Fintype I] in
theorem pure_eq (h : ∀ i ∈ A, q i) :
    body ν T M R K x q flag j A z = observe (x z).1 (corrected ν T M R K x A) := by
  have he : cluster ν T M R K x q flag j A = corrected ν T M R K x A := by
    funext σ
    rw [cluster,filter_true_of_mem h,prod_eq_one (fun i hi => ite_eq_left (h i hi)),mul_one]
  rw [body,he]

omit [Fintype I] in
theorem pure_center (hν : IsFreeBoundaryState betaChi ν)
    (hn : A.Nonempty) (hk : A.card ≤ K) (h : ∀ i ∈ A, q i) :
    (∫ σ, body ν T M R K x q flag j A z σ ∂ν.toMeasure) = 0 := by
  rw [pure_eq h]
  exact (integral_translate hν (-(x z).1) (continuous_corrected ..).measurable).trans
    (mean_corrected hn hk)

def normalization (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (e : LatticeBond) : ℝ :=
  if e ∈ sites R then (Real.sqrt (boxDensity ν R))⁻¹ else 0

private theorem leg_coord (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (j : Fin 2) (e : LatticeBond) (σ : SpinConfiguration 2) :
    leg ν R true j e σ = normalization ν R e * (σ e.1).val j := by
  simp only [leg,normalization,↓reduceIte]
  split_ifs
  · rw [mul_comm,div_eq_mul_inv]
  · rw [zero_mul]

theorem body_mode (hν : IsFreeBoundaryState betaChi ν)
    (hn : A.Nonempty) (hk : A.card ≤ K) (h : ∀ i ∈ A, gap (x i) (x z) ≤ ↑(l/2 : ℕ)) :
    Mode ν l (legs q flag A) (body ν T M R K x q flag j A z) := by
  constructor
  · intro h0
    have hq := legs_zero.mp h0
    refine ⟨?_,pure_center hν hn hk hq⟩
    rw [pure_eq hq]
    exact scalar h
  · intro h1
    obtain ⟨rfl,i,hi,hq,hh⟩ := legs_one h1
    let X := observe (x z).1 (corrected ν T M R K x (A.filter q))
    let b := normalization ν R (x i)
    let Y := b • X
    have hs (j) (hj : j ∈ A.filter q) := h j (mem_filter.mp hj).1
    have hd : DependsOn X (box (l/2) : Set Site) := Induction.thermal_depends hs
    have hc : IsScalarProbe X := scalar hs
    have hy : DependsOn Y (box (l/2) : Set Site) :=
      fun _ _ he => congrArg (b * ·) (hd he)
    have hu : IsScalarProbe Y :=
      ⟨hc.bounded.smul b,⟨_,hy⟩,fun O σ τ he => congrArg (b * ·) (hc.orthogonal O σ τ he)⟩
    refine ⟨Y,-(x z).1 + (x i).1,j,hu,hy,site_inside (h i hi),?_⟩
    funext σ
    let τ : SpinConfiguration 2 := shift (-(x z).1) σ
    have hp : (∏ j' ∈ A, if q j' then (1:ℝ) else leg ν R true j (x j') τ) =
        leg ν R true j (x i) τ := by
      rw [prod_eq_single_of_mem i hi,ite_eq_right hq]
      exact fun k hk hne => ite_eq_left (hh k hk hne)
    change X σ * (∏ j' ∈ A, if q j' then (1:ℝ) else leg ν R true j (x j') τ) =
      b * X σ * (τ (x i).1).val j
    rw [hp,leg_coord,← mul_assoc,mul_comm (X σ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
