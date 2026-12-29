module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Convergence

/-! A scalar criterion for the residual. Only the overlap of the
actual pulse with a single centered heat bond is measured. Both
indices may be selected on cofinal sets, with either sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Collision (HasProducts)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {δ ε : ℝ}
    {X : ℕ → Pulse} {n : ℕ}

def overlap (ν : State) (hS : IsRawField S) (f : RealTest) (X : Pulse)
    (n : ℕ) (hn : 0 < n) :=
  copyPair ν (width 1 n) (Unit.U ν 0) (X.actual ν hS f (reciprocal n hn)) / D ν (width 1 n)

def Saturated (ν : State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (X : ℕ → Pulse) : Prop :=
  ∀ (u : ℕ → ℕ) (hu : ∀ i, 0 < u i), StrictMono u →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q →
    ∀ δ > (0:ℝ), ∃ᶠ m in atTop, ∃ᶠ i in atTop,
      1 - δ ≤ |overlap ν hS f (X m) (u i) (hu i)|

theorem overlap_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (f : RealTest)
    (Y : Pulse) (hn : 0 < n) :
    overlap ν hS f Y n hn = ⟪direction ν (width 1 n) 0, lattice ν hS f Y n hn⟫_ℝ := by
  rw [overlap, ← inner_predicted hν, predicted_heat, direction, real_inner_smul_left,
    inv_mul_eq_div]
  rfl

def Close (ν : State) (n : ℕ) (v : Vector ν) (d : ℝ) :=
  ∃ c : ℝ, ‖v - c • P ν (width 1 n) 0‖ ≤ d

theorem close_of_pair (hν : IsFreeBoundaryState betaChi ν) {v : Vector ν}
    (he : 0 < ε) (hd : δ ≤ 1) (hε : 4*δ ≤ ε^2)
    (hv : ‖v‖ ≤ 1+δ) (hp : 1-δ ≤ |⟪direction ν (width 1 n) 0,v⟫_ℝ|) :
    Close ν n v ε := by
  let w := direction ν (width 1 n) 0
  let c := ⟪w,v⟫_ℝ
  refine ⟨c * (D ν (width 1 n))⁻¹, ?_⟩
  rw [mul_smul]
  change ‖v - c • w‖ ≤ ε
  have hx : (1-δ)^2 ≤ c^2 :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hd) hp 2).trans_eq (sq_abs _)
  apply le_of_sq_le_sq _ he.le
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm w v, norm_smul, Real.norm_eq_abs,
    show ‖w‖ = 1 from norm_direction hν _ _, mul_one, sq_abs]
  change ‖v‖^2 - 2*(c*c) + c^2 ≤ ε^2
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2,hx,hε]

theorem Close.transfer {v w : Vector ν} (h : Close ν n w (δ/2)) (he : ‖v-w‖ < δ/2) :
    Close ν n v δ := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  rw [← dist_eq_norm] at hc he ⊢
  exact (dist_triangle _ _ _).trans ((add_le_add he.le hc).trans_eq (add_halves δ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
