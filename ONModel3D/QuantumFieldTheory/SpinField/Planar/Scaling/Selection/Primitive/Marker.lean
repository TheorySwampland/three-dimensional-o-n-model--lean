module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Formal
public import UniqueCFT.Analysis.Rigidity.Arc.FiniteRead
public import UniqueCFT.Analysis.Rigidity.Arc.Transport

/-! The marker is chosen on a single finite stationary algebra. Reciprocity
is required only on its one-variable projections. Differentiation of the
formal force always precedes passage to that algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open MvPowerSeries UniqueCFT.Rigidity.Arc
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing

variable {ι : Type}

theorem complexSeries_pderiv (p : MvPowerSeries ι ℝ) (j : ι) :
    pderiv j (complexSeries ι p) = complexSeries ι (pderiv j p) := by
  change pderiv j (MvPowerSeries.map (algebraMap ℝ ℂ) p) =
    MvPowerSeries.map (algebraMap ℝ ℂ) (pderiv j p)
  ext d
  rw [coeff_pderiv,coeff_map,coeff_map,coeff_pderiv,map_mul,map_add,map_natCast,map_one]

variable [Fintype ι]

/-- Intertwining of the one-step derivative with marker evolution
transports the reciprocal bilinear form to the drift coordinates. -/
theorem symmetric_marker_product {A R V : Type*} [CommRing A] [CommRing R]
    [AddCommGroup V] [Module A V] {D : ι → ι → A}
    (K : ι → V) (U : Module.End A V) (H : V →ₗ[A] V →ₗ[A] A)
    (hk : ∀ j, U (K j) - K j = ∑ l, D l j • K l)
    (ψ : A →+* R)
    (hs : ∀ v w, ψ (H v w) = ψ (H w v) ∧ ψ (H (U v) w) = ψ (H v (U w)))
    (i j : ι) :
    ψ (∑ l, H (K i) (K l) * D l j) = ψ (∑ l, H (K j) (K l) * D l i) := by
  have he (i j : ι) : (∑ l, H (K i) (K l) * D l j) = H (K i) (U (K j) - K j) := by
    rw [hk,map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul,smul_eq_mul,mul_comm]
  rw [he,he]
  exact transport_symmetric LinearMap.id LinearMap.id LinearMap.id H
    (D := U - LinearMap.id) (T := U) (U := U) (fun _ => rfl) (fun _ => rfl)
    ψ hs (K i) (K j)

/-- The coordinates of the marker may depend on the cutoff. Only the
constant pairing on the drift space is fixed across all cutoffs. -/
def StationaryPairing (F : ι → MvPowerSeries ι ℝ) (hz : ∀ i, constantCoeff (F i) = 0)
    (B : ι → ι → ℝ) : Prop :=
  ∀ N : ℕ, ∃ M ≥ N, let A := QuotientRing ι F M
    ∃ (κ : Type) (K : ι → κ → A) (U : Module.End A (κ → A))
      (H : (κ → A) →ₗ[A] (κ → A) →ₗ[A] A),
      (∀ i j, residue F M hz (H (K i) (K j)) = B i j) ∧
      (∀ j, U (K j) - K j = ∑ l, read F M (pderiv j (F l)) • K l) ∧
      ∀ n ≤ M, ∀ ψ : A →ₐ[ℝ] RealJet n, ∀ v w,
        ψ (H v w) = ψ (H w v) ∧ ψ (H (U v) w) = ψ (H v (U w))

variable {F : ι → MvPowerSeries ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}
    {B : ι → ι → ℝ}

theorem StationaryPairing.formal (h : StationaryPairing F hz B) :
    FormalPairingTest (fun i => complexSeries ι (F i)) (fun i j => (B i j : ℂ)) := by
  intro N
  obtain ⟨M,hM,κ,K,U,H,hB,hk,hs⟩ := h N
  refine ⟨fun i j => complexLift F M (H (K i) (K j)),?_,?_⟩
  · intro i j
    rw [lift_constant F M hz,hB]
  intro n hn φ hl hf i j
  have hm := hn.trans hM
  let ψ := evaluate F M φ hm hl hf
  have he := symmetric_marker_product (D := fun l j => read F M (pderiv j (F l)))
    K U H hk ψ.toRingHom (hs n hm ψ) i j
  have hv := congrArg (fun z : RealJet n => z.val) he
  change arc F M φ hm hl hf (∑ l, H (K i) (K l) * read F M (pderiv j (F l))) =
    arc F M φ hm hl hf (∑ l, H (K j) (K l) * read F M (pderiv i (F l))) at hv
  simp only [map_sum,map_mul,arc_read F M φ hm hl hf] at hv
  rw [skewDerivative,map_sub,sub_eq_zero]
  simp only [map_sum,map_mul,complexSeries_pderiv,arc_lift F M φ hm hl hf]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
