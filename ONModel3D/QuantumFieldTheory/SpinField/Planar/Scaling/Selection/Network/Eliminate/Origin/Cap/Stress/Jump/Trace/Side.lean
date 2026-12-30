module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Uniform.Bound

/-! On either time half-space the signed volume integral of the charge
density equals the plane trace. This uses just the divergence equation
away from the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump

open Set Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux Stress.WardFlux.Single
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {y : Config 2 n}
    {g : Point 2 → ℝ} {c : Fin n → ℝ} {R s : ℝ}

def side (σ : ℝ) : Set (Point 2) := {x | 0 < σ*x 0}

theorem measurable_side (σ : ℝ) : MeasurableSet (side σ) :=
  measurableSet_lt measurable_const (measurable_const.mul (measurable_pi_apply 0))

private theorem positive (hs : 0 < s) :
    side 1 ∩ (slab R (-R) (-s) ∪ slab R s R) = slab R s R := by
  ext x
  simp only [mem_inter_iff,mem_union,side,mem_ofPred_eq,one_mul]
  constructor
  · rintro ⟨hx,h | h⟩
    · exact (hx.not_ge ((mem_slab.mp h).1.2.trans (neg_nonpos.mpr hs.le))).elim
    exact h
  exact fun h => ⟨hs.trans_le (mem_slab.mp h).1.1,Or.inr h⟩

private theorem negative (hs : 0 < s) :
    side (-1) ∩ (slab R (-R) (-s) ∪ slab R s R) = slab R (-R) (-s) := by
  ext x
  simp only [mem_inter_iff,mem_union,side,mem_ofPred_eq,neg_one_mul,neg_pos]
  constructor
  · rintro ⟨hx,h | h⟩
    · exact h
    exact (hx.not_ge (hs.le.trans (mem_slab.mp h).1.1)).elim
  exact fun h => ⟨(mem_slab.mp h).1.2.trans_lt (neg_lt_zero.mpr hs),Or.inl h⟩

theorem face_trace (hg : Fields G) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i) (ho : ∀ i, y i 0 ≠ 0 → c i = 0)
    {f : ℂ → ℝ} (hR : 0 < R) (small : ∀ x ∈ tsupport g, ∀ k, |x k| < R)
    (hs₀ : 0 < s) (hsR : s < R) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ht : ∀ z : ℂ, g ![σ*s,z.re,z.im] = f z) :
    (∫ x in slab R (-R) (-s) ∪ slab R s R, -σ * (side σ).indicator (density G l g y) x) =
      ∫ z : ℂ, f z * entry G l y 0 0 ![σ*s,z.re,z.im] := by
  let J (i : Fin 3) (x : Point 2) := g x * entry G l y i 0 x
  have hi := weight_integrable hg l hy hs hc he
  have hJ (i x) (hx : J i x ≠ 0) := small x (subset_tsupport g (left_ne_zero_of_mul hx))
  obtain ⟨hD,hdiv⟩ := field_regular hg l hy hs he ho
  have hz (t : ℝ) (ht : |t| = R) : (∫ z : ℂ, J 0 ![t,z.re,z.im]) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    by_contra h
    exact (hJ _ _ h 0).ne ht
  rw [integral_const_mul,integral_indicator (measurable_side σ),Measure.restrict_restrict (measurable_side σ)]
  rcases hσ with rfl | rfl
  · simp only [one_mul] at ht ⊢
    rw [positive hs₀,flux_slab hJ hD hi hdiv hR hsR.le (fun h => hs₀.not_ge h.1),
      hz R (abs_of_pos hR),zero_sub,neg_one_mul,neg_neg]
    exact integral_congr_ae (.of_forall fun z => by simp only [J,ht])
  · simp only [neg_one_mul] at ht ⊢
    rw [negative hs₀,flux_slab hJ hD hi hdiv hR (neg_le_neg hsR.le)
      (fun h => (neg_lt_zero.mpr hs₀).not_ge h.2),
      hz (-R) ((abs_neg R).trans (abs_of_pos hR)),sub_zero,neg_neg,one_mul]
    exact integral_congr_ae (.of_forall fun z => by simp only [J,ht])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump
end
