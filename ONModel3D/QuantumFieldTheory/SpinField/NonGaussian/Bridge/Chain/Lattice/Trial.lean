module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Sequence

/-! The normalised window experiment in a free box, built from one leg profile and finitely many mark profiles. A one-site experiment is used in the irrelevant case of a zero variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Projection (shortage)
open Marks (dose powerTime ensemble)
open scoped Topology ENNReal
variable {J : Type} [Fintype J]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {η M M' : ℝ} {n L : ℕ}
  {ψ : J → Point 2 → ℝ} {A : Point 2 → ℝ}

section Graph
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

theorem powerTime_smul (g : Graph I E) {w V : I → ℝ} (hw : 0 ≤ w) (hV : 0 ≤ V) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    powerTime g (c • w) V 1 m = c^2 * powerTime g w V 1 m := by
  have hm : Measurable fun r : I → ℝ => ENNReal.ofReal (dose V 1 r^m) :=
    ((Marks.dose_cont V 1).pow m).measurable.ennreal_ofReal
  have he {u : I → ℝ} (hu : 0 ≤ u) :
      ENNReal.ofReal (powerTime g u V 1 m) = window g u u 1 fun r => ENNReal.ofReal (dose V 1 r^m) := by
    have := Marks.ensemble_finite g hu 1
    rw [powerTime,ofReal_integral_eq_lintegral_ofReal (f := fun r => dose V 1 r^m)
      (Marks.ensemble_integrable g hu 1 ((Marks.dose_cont V 1).pow m))
      ((Marks.ensemble_bound g u 1).mono fun r hr => pow_nonneg (Marks.dose_nonneg hV hr.2) m),
      ensemble_one g u hm]
  have hn {u : I → ℝ} : 0 ≤ powerTime g u V 1 m :=
    Marks.integral_nonneg g u 1 fun r _ hr => pow_nonneg (Marks.dose_nonneg hV hr) m
  have hz : window g (c • w) (c • w) 1 (fun r => ENNReal.ofReal (dose V 1 r^m)) =
      ENNReal.ofReal (c^2) * window g w w 1 fun r => ENNReal.ofReal (dose V 1 r^m) := by
    simp only [window,Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul hc,Finset.mul_sum,sq]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [← ENNReal.ofReal_eq_ofReal_iff hn (mul_nonneg (sq_nonneg c) hn),he (smul_nonneg hc hw),
    ENNReal.ofReal_mul (sq_nonneg c),he hw,hz]

theorem shortage_smul (g : Graph I E) (c : ℝ) (w : I → ℝ) :
    shortage g (c • w) 1 = c^4 * shortage g w 1 := by
  have h := fourfold_smul c w (gap g)
  rw [← shortage_sum,← shortage_sum] at h
  linarith only [h]
end Graph

/-- The leg profile divided by its standard deviation in the box. -/
def base (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (A : Point 2 → ℝ) :
    ↥Λ → ℝ := (Real.sqrt (legBox Λ ν n A A))⁻¹ • inside Λ (leg ν n A)

theorem base_nonneg (hν : IsFreeBoundaryState betaChi ν) (hA : Bump A M L) : 0 ≤ base Λ ν n A :=
  smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun x => leg_nonneg hν hA x.val

theorem base_unit (h : 0 < legBox Λ ν n A A) :
    variance (freeGraph betaChi_pos.le Λ) (base Λ ν n A) 1 = 1 := by
  rw [base,variance_smul,variance_leg,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

/-- The experiment in one box. -/
def experiment (hν : IsFreeBoundaryState betaChi ν) (hA : Bump A M L) (hψ : ∀ j, Bump (ψ j) M' L)
    (h : 0 < legBox Λ ν n A A) : Signed.Trial J :=
  let _ : Nonempty ↥Λ := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp [legBox] at h
  { I := ↥Λ
    E := _
    graph := freeGraph betaChi_pos.le Λ
    w := base Λ ν n A
    W := fun j => inside Λ (mark ν n (ψ j))
    V := inside Λ (mark ν n (∑ j, ψ j))
    ordinary := base_nonneg hν hA
    double := fun j x => mark_nonneg hν (hψ j) x.val
    positive := fun x => mark_nonneg hν (Bump.sum Finset.univ fun j _ => hψ j) x.val
    envelope := fun j x => by
      refine div_le_div_of_nonneg_right ?_ (markUnit_pos hν n).le
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (f := fun j => ψ j (Harmonic.Spatial.point n x.val))
        (fun j _ => (hψ j).nonneg _) (Finset.mem_univ j)
    unit := base_unit h }

/-- One site with a unit window and no marks. -/
def trivialTrial (J : Type) : Signed.Trial J where
  I := Unit
  E := Empty
  graph := ⟨Empty.elim,Empty.elim,Empty.elim,fun e => e.elim⟩
  w := 1
  W := 0
  V := 0
  ordinary := zero_le_one
  double := le_rfl
  positive := le_rfl
  envelope := fun _ => le_rfl
  unit := by
    simp [variance,spread,response_self (q := (1 : Unit → ℝ)) (g := ⟨Empty.elim,Empty.elim,Empty.elim,fun e => e.elim⟩) zero_le_one]

open Classical in
def trial (hν : IsFreeBoundaryState betaChi ν) (hA : Bump A M L) (hψ : ∀ j, Bump (ψ j) M' L)
    (Λ : Finset Site) (n : ℕ) : Signed.Trial J :=
  if h : 0 < legBox Λ ν n A A then experiment hν hA hψ h else trivialTrial J

theorem trial_eq (hν : IsFreeBoundaryState betaChi ν) (hA : Bump A M L) (hψ : ∀ j, Bump (ψ j) M' L)
    (h : 0 < legBox Λ ν n A A) : trial hν hA hψ Λ n = experiment hν hA hψ h := dite_eq_left h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
