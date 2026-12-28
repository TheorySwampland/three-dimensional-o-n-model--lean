module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Shell

/-! A local flux about one magnetic point. The derivative of the full collision
mask gives the sum of these fluxes once the magnetic positions are separated at
the cutoff scale. All signs use the outward normal of the deleted ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT
open Fixed.Construction.Response (continuous_weight)

variable {n k : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
  {l : Fin n → Fin 2} {x : Point 2} {y : Config 2 n} {i : Fin n} {b : Fin 3}

/-- The outward traction paired with the normal derivative of the deletion. -/
def traction (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2) (k : ℕ)
    (y : Config 2 n) (i : Fin n) (b : Fin 3) (x : Point 2) : ℝ :=
  ∑ a : Fin 3, entry G l y a b x * fderiv ℝ (gate k (y i)) x (Pi.single a 1)

theorem traction_support (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (k : ℕ) (y : Config 2 n) (i : Fin n) (b : Fin 3) :
    tsupport (traction G l k y i b) ⊆ tsupport (fderiv ℝ (gate k (y i))) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra h
  exact hz (by simp [traction, image_eq_zero_of_notMem_tsupport h])

theorem traction_compact (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (k : ℕ) (y : Config 2 n) (i : Fin n) (b : Fin 3) :
    HasCompactSupport (traction G l k y i b) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    ((traction_support G l k y i b).trans ((gate_derivative_support k (y i)).trans
      Set.sdiff_subset))

theorem traction_continuous (hg : G.IsConformal (fun _ => Δ)) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) :
    Continuous (traction G l k y i b) := by
  refine continuous_finsetSum _ fun a _ => continuous_weight
    (((gate_smooth k (y i)).continuous_fderiv (by simp)).clm_apply continuous_const) ?_
  intro z hz
  have hs : z ∈ tsupport (fderiv ℝ (gate k (y i))) :=
    (tsupport_comp_subset (g := fun D : Point 2 →L[ℝ] ℝ => D (Pi.single a 1))
      rfl (fderiv ℝ (gate k (y i)))) hz
  exact (entry_smooth hg l (h.distinct i hs) a b).continuousAt

theorem traction_integrable (hg : G.IsConformal (fun _ => Δ)) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) {u : Point 2 → ℝ} (hu : Continuous u) :
    Integrable (fun x => traction G l k y i b x * u x) :=
  ((traction_continuous hg h l i b).mul hu).integrable_of_hasCompactSupport
    (traction_compact G l k y i b).mul_right

/-- The sign is negative because integration takes place outside the balls. -/
def mode (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2) (k : ℕ)
    (y : Config 2 n) (i : Fin n) (b : Fin 3) (u : Point 2 → ℝ) : ℝ :=
  -(∫ x, traction G l k y i b x * u x)

theorem mode_add (hg : G.IsConformal (fun _ => Δ)) (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3)
    {u w : Point 2 → ℝ} (hu : Continuous u) (hw : Continuous w) :
    mode G l k y i b (u + w) = mode G l k y i b u + mode G l k y i b w := by
  simp only [mode, Pi.add_apply, mul_add,
    integral_add (traction_integrable hg h l i b hu) (traction_integrable hg h l i b hw),
    neg_add]

theorem mode_const_mul (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (k : ℕ) (y : Config 2 n) (i : Fin n) (b : Fin 3) (c : ℝ) (u : Point 2 → ℝ) :
    mode G l k y i b (fun x => c * u x) = c * mode G l k y i b u := by
  simp only [mode, mul_left_comm _ c, integral_const_mul, mul_neg]

theorem charge_eq_sum (hg : G.IsConformal (fun _ => Δ)) (h : Apart k y)
    (l : Fin n → Fin 2) (v : Fin 3 → RealTest) :
    charge G l v k y = ∑ i : Fin n, ∑ b : Fin 3, mode G l k y i b (v b) := by
  have he (x : Point 2) (b : Fin 3) :
      (∑ a : Fin 3, entry G l y a b x *
        fderiv ℝ (fun z => collisionMask n k (Fin.cons z y)) x (Pi.single a 1)) * v b x =
      ∑ i : Fin n, traction G l k y i b x * v b x := by
    simp only [h.mask_derivative, sum_apply, Finset.mul_sum, traction, ← Finset.sum_mul]
    rw [Finset.sum_comm]
  have hi (i : Fin n) (b : Fin 3) := traction_integrable hg h l i b (v b).continuous
  simp only [charge, boundary, he, mode]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun i _ => hi i b)]
  simp only [Finset.sum_neg_distrib]
  refine congrArg Neg.neg ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => integral_finsetSum _ fun i _ => hi i b

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
