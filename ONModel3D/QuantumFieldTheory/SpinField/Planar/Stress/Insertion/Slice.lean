module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Diagonal
import UniqueCFT.Field.TwoPointGeometry

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel Conformal)
open Filter MeasureTheory
open scoped Topology ContDiff

/-! Transport a Fubini slice to any prescribed nonzero half-displacement. -/

namespace Insertion

/-- At fixed nonzero width, coincidences involving either of the two
endpoints still form a null set. -/
theorem ae_pairConfig {u : Point 2} (hu : u ≠ 0) (n : ℕ) :
    ∀ᵐ p : Point 2 × Config 2 n, Function.Injective (pairConfig u p) := by
  have hshift (v : Point 2) :
      ∀ᵐ p : Point 2 × Config 2 n, Function.Injective (Fin.cons (p.1 + v) p.2) := by
    have hm := (measurePreserving_add_right (volume : Measure (Point 2)) v).prod
      (MeasurePreserving.id (volume : Measure (Config 2 n)))
    exact hm.quasiMeasurePreserving.ae (ae_injective_cons n)
  filter_upwards [hshift u, hshift (-u)] with p hp hn
  refine Fin.cons_injective_iff.mpr ⟨?_, by simpa only [sub_eq_add_neg] using hn⟩
  rintro ⟨i, hi⟩
  revert hi
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, sub_eq_add_neg]
    intro he
    exact hu (neg_eq_self.mp (add_left_cancel he))
  · rw [Fin.cons_succ]
    exact fun he => (Fin.cons_injective_iff.mp hp).1 ⟨j, he⟩

/-- The same Euclidean similarity acts on the pair center, its two ends,
and every spectator. -/
private theorem exists_pair_similarity {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) (n : ℕ) :
    ∃ (Q : Tensor) (r : ℝ) (e : (Point 2 × Config 2 n) ≃ₗ[ℝ] Point 2 × Config 2 n),
      Q.transpose * Q = 1 ∧ 0 < r ∧
      ∀ (p : Point 2 × Config 2 n) (i : Fin (n + 2)),
        r • Q.mulVec (pairConfig u p i) + 0 = pairConfig v (e p) i := by
  let r := radius v / radius u
  have hr : 0 < r := div_pos (Geometry.radius_pos hv) (Geometry.radius_pos hu)
  have hvu : radius (r • u) = radius v := by
    rw [Geometry.radius_smul hr.le, div_mul_cancel₀ _ (Geometry.radius_pos hu).ne']
  obtain ⟨Q, hQ, he⟩ := UniqueCFT.exists_orthogonal_of_dotProduct_eq (r • u) v
    (by rw [← Geometry.radius_sq, ← Geometry.radius_sq, hvu])
  rw [Matrix.mulVec_smul] at he
  let L : Point 2 →ₗ[ℝ] Point 2 := r • Q.mulVecLin
  have hL : Function.Injective L := by
    intro x y h
    change r • Q.mulVec x = r • Q.mulVec y at h
    have h' := congrArg Q.transpose.mulVec (smul_right_injective _ hr.ne' h)
    simpa only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using h'
  let R := LinearEquiv.ofInjectiveEndo L hL
  let e := R.prodCongr (LinearEquiv.piCongrRight fun _ : Fin n => R)
  refine ⟨Q, r, e, hQ, hr, ?_⟩
  intro p i
  rw [add_zero]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
  · simp only [pairConfig, Fin.cons_zero, Matrix.mulVec_add, smul_add, he]
    rfl
  · simp only [pairConfig, Fin.cons_succ, Fin.cons_zero, Matrix.mulVec_sub, smul_sub, he]
    rfl
  · simp only [pairConfig, Fin.cons_succ]
    rfl

variable {K : Kernel 2} {Δ : ℝ} {n : ℕ}

/-- A similarity takes each prescribed nonzero half-displacement into a
good slice. The covariance factor is independent of the spectator positions. -/
theorem local_pair (hk : Conformal K Δ) (l : Fin (n + 2) → Fin 2)
    (hi : LocallyIntegrable (K (n + 2) l)) {u : Point 2} (hu : u ≠ 0) :
    LocallyIntegrable (K (n + 2) l ∘ pairConfig u) := by
  obtain ⟨v, hv, hi'⟩ := ((Measure.ae_ne volume (0 : Point 2)).and (ae_local_pair hi)).exists
  obtain ⟨Q, r, e, hQ, hr, he⟩ := exists_pair_similarity hu hv n
  let := windowVolume n
  have hp := local_pullback e hi'
  let c : ℝ := r ^ (-((n + 2 : ℕ) : ℝ) * Δ)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  apply (hp.smul c⁻¹).congr
  filter_upwards [ae_pairConfig hu n] with p hin
  have hx := (hk (n + 2) l (pairConfig u p) hin).1 Q 0 r hQ hr
  rw [funext (he p)] at hx
  change c⁻¹ * K (n + 2) l (pairConfig v (e p)) = K (n + 2) l (pairConfig u p)
  exact (congrArg (c⁻¹ * ·) hx).trans (inv_mul_cancel_left₀ hc _)

/-- Distinct pure magnetic values uniquely fix the almost-everywhere restriction
of a mixed kernel to an antipodal pair. -/
theorem pair_ae_eq {G : ScalarStressKernel 2 (Fin 2)}
    (hG : ∀ m (a : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ a) x = K m a x) (l : Fin (n + 2) → Fin 2) {u : Point 2} (hu : u ≠ 0) :
    (G (n + 2) (.inl ∘ l) ∘ pairConfig u) =ᵐ[volume] (K (n + 2) l ∘ pairConfig u) :=
  (ae_pairConfig hu n).mono fun _ hin => hG _ l _ hin

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
