module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special

/-! A translation of the exterior radial word. The transported column
contributes no charge. The remaining action is the affine Jacobian of
the special conformal vector field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial
open StressTensor.Charge (Window)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {u : Point 2}

private theorem radius_sq_smooth : ContDiff ℝ ∞ (fun z : Point 2 => radius z ^ 2) :=
  Window.radius_square_smooth

theorem special_smooth (j : Fin 3) : ContDiff ℝ ∞ (fun z => specialField z j) :=
  ((contDiff_const (c := (2:ℝ)) |>.mul (contDiff_apply ℝ _ j)).smul
    (contDiff_id (E := Point 2))).sub (radius_sq_smooth.smul
      (contDiff_const (c := axis (d := 2) j)))

theorem jac_special (j : Fin 3) (u : Point 2) (a b : Fin 3) :
    jac (fun z => specialField z j) u a b =
      specialFrame u j a b + if a = b then 2 * u j else 0 := by
  have hj := hasFDerivAt_apply (𝕜 := ℝ) j u
  have ha := hasFDerivAt_apply (𝕜 := ℝ) a u
  have hr := (radius_sq_smooth.differentiable (by simp) u).hasFDerivAt
  have he : fderiv ℝ (fun z => radius z ^ 2) u (axis b) = 2 * u b := by
    simpa only [id_eq, deriv_id', one_mul] using!
      Window.radial_partial (χ := id) contDiff_id u b
  have hd := ((hj.const_mul (2:ℝ)).fun_mul ha).fun_sub
    (hr.mul_const (axis (d := 2) j a))
  change fderiv ℝ (fun z : Point 2 => (2 * z j) * z a - radius z ^ 2 * axis (d := 2) j a)
    u (axis b) = _
  rw [hd.fderiv]
  simp only [specialFrame, sub_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, he, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply]
  simp only [axis, Pi.single_apply]
  split_ifs <;> first | ring1 | grind

def weighted (c : Column) (j : Fin 3) : Column := fun a u => u j * c a u

def traceColumn (C : Fin 3 → Column) : Column := fun a u => ∑ t, u t * C t a u

def specialColumn (C : Fin 3 → Column) (b j : Fin 3) : Column :=
  fun a u => 2 * (weighted (C b) j a u - weighted (C j) b a u +
    (if b = j then 1 else 0) * traceColumn C a u)

theorem special_sum (C : Fin 3 → Column) (j b a : Fin 3) (u : Point 2) :
    (∑ t, jac (fun z => specialField z j) u t b * C t a u) =
      specialColumn C b j a u := by
  have he (t : Fin 3) : jac (fun z => specialField z j) u t b * C t a u =
      2 * ((if t = b then u j * C t a u else 0) -
        (if t = j then u b * C t a u else 0) +
        (if b = j then (1 : ℝ) else 0) * (u t * C t a u)) := by
    rw [jac_special]
    simp only [specialFrame, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, axis, Pi.single_apply]
    split_ifs <;> ring
  simp only [he, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, specialColumn, weighted, traceColumn]

theorem observed_special (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ∈ transition) (i : Fin 2) (l : Fin n → Fin 2) (a b j : Fin 3) :
    observed hg i b (P G Δ l x j) a u =
      transport (fun z => specialField z j) (physical G Δ i l x b) a u +
        specialColumn (physical G Δ i l x) b j a u := by
  have hr (s t : Fin 3) : specialFrame u j s t = -specialFrame u j t s :=
    congrArg (fun A : Tensor => A t s) (Chart.specialFrame_skew j u)
  have hc := transport_identity hg hx hu i l a b (fun z => specialField z j)
    (specialFrame u j) (2*u j) hr (jac_special j u)
  rw [special_sum, show (3:ℝ)*(2*u j) = 6*u j by ring] at hc
  change ⟪jointState hg i (Matrix.single a b 1) u,
    fderiv ℝ (state G Δ l) x (Insertion.Radial.translation n j)⟫_ℝ = _
  rw [jointState_derivative hg i _ hu l hx, correlator_special hg hx
    (transition_inside hu).1 (transition_inside hu).2]
  exact hc

theorem weighted_admissible {c : Column} (hc : Admissible c) (j : Fin 3) :
    Admissible (weighted c j) := hc.scale (continuous_apply j)

theorem traceColumn_admissible {C : Fin 3 → Column} (hc : ∀ b, Admissible (C b)) :
    Admissible (traceColumn C) := by
  intro a z hz
  unfold ContinuousAt traceColumn
  exact tendsto_finsetSum _ fun t _ => weighted_admissible (hc t) t a z hz

theorem special_admissible {C : Fin 3 → Column} (hc : ∀ b, Admissible (C b)) (b j : Fin 3) :
    Admissible (specialColumn C b j) :=
  (((weighted_admissible (hc b) j).sub (weighted_admissible (hc j) b)).add
    ((traceColumn_admissible hc).scale continuous_const)).scale continuous_const

theorem charge_special (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b j : Fin 3) :
    ⟪chargeState hg i b, P G Δ l x j⟫_ℝ =
      flux (specialColumn (physical G Δ i l x) b j) := by
  rw [← flux_observed]
  exact flux_of_transport (special_smooth j) (physical_regular hg i l hx b)
    (physical_closed hg i l hx b) (observed_admissible _ _ _ _)
    (special_admissible (fun t => (physical_regular hg i l hx t).admissible) b j)
    (fun a _ h => observed_special hg hx h i l a b j)

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
