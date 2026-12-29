module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Relay

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (combine)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
  {Q : FieldLaw 2} {Δ K C : ℝ} {a : ℕ → Spacing} {r : ℕ → ℕ}

abbrev Exterior := Label (1/4) (1/2)

/-- A finite set of inverted point words and one varying mirror suffice.
No varying lattice row occurs in the requested limit. -/
def Response (Q : FieldLaw 2) (Δ : ℝ) (a : ℕ → Spacing) (r : ℕ → ℕ) (K C : ℝ) : Prop :=
  ∀ (X : ∀ i, Wall.Test (r i)) (M : ℝ), 0 ≤ M →
    (∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M) →
    ∀ (S : Finset Exterior) (h : ℕ → ℕ) (u : ℝ), K < u →
      Tendsto (fun i => (h i : ℝ) / r i) atTop (𝓝 u) →
    ∃ (l : ℕ → ℕ) (w : space Q Δ), Tendsto l atTop atTop ∧ ‖w‖ ≤ C*M ∧
      (∀ v ∈ S, Tendsto (fun i => ∫ σ, (outerWord hν (a (l i)) Δ v.val).val σ *
          (X (l i)).val σ ∂ν.toMeasure) atTop (𝓝 ⟪pointVector Q Δ v,w⟫)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
        Shell.mirror ν (X (l i)).val (h (l i)) ≤ ‖step Q Δ (K/u) w‖ + ε

private theorem outer_limit (d : Exterior →₀ ℝ) (X : ∀ i, Wall.Test (r i)) (w : space Q Δ)
    (h : ∀ v ∈ d.support, Tendsto (fun i => ∫ σ,
      (outerWord hν (a i) Δ v.val).val σ * (X i).val σ ∂ν.toMeasure)
      atTop (𝓝 ⟪pointVector Q Δ v,w⟫)) :
    Tendsto (fun i => ∫ σ, (outer hν (a i) Δ d).val σ * (X i).val σ ∂ν.toMeasure)
      atTop (𝓝 ⟪combine (pointVector Q Δ) d,w⟫) := by
  have ht := tendsto_finsetSum (Finset.univ : Finset d.support) fun v _ =>
    (h v.val v.property).const_mul (d v.val)
  have he : ⟪combine (pointVector Q Δ) d,w⟫ =
      ∑ v : d.support, d v.val * ⟪pointVector Q Δ v.val,w⟫ := by
    rw [combine,Finsupp.sum,← Finset.sum_attach d.support,Finset.univ_eq_attach,sum_inner]
    exact Finset.sum_congr rfl fun v _ => real_inner_smul_left _ _ _
  rw [he]
  refine ht.congr fun i => ?_
  simp only [outer_apply,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun v _ =>
    ((((outerWord hν (a i) Δ v.val.val).property).mul
      (X i).property.1).integrable ν).const_mul _)]
  simp only [integral_const_mul]

theorem relay [FiniteDimensional ℝ (low Q Δ 21)]
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ (low Q Δ 21))
    (d : κ → Exterior →₀ ℝ)
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → Response hν Q Δ (a ∘ k) (r ∘ k) K C) :
    Wall.Relay ν e r (fun n i => outer hν (a n) Δ (d i)) (realize e d Q Δ).adjoint K C := by
  classical
  intro k hk X M hM hx j u hu ht
  let S := Finset.univ.biUnion fun i => (d i).support
  obtain ⟨l,w,hl,hw,he,hm⟩ := h k hk X M hM hx S j u hu ht
  refine ⟨l,w,hl,hw,?_,hm⟩
  have hs (i : κ) : ∀ v ∈ (d i).support, v ∈ S :=
    fun _ hv => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩
  let T := (realize e d Q Δ).adjoint
  have hT (i : κ) : ⟪e i,T w⟫ = ⟪combine (pointVector Q Δ) (d i),w⟫ := by
    have hy : realize e d Q Δ (e i) = combine (pointVector Q Δ) (d i) := by
      rw [realize_apply]
      simp only [e.inner_eq_ite,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
    unfold T
    rw [ContinuousLinearMap.adjoint_inner_right,hy]
  have ht' := tendsto_finsetSum (Finset.univ : Finset κ) fun i _ =>
    (outer_limit hν (a := a ∘ k ∘ l) (r := r ∘ k ∘ l) (d i) (fun n => X (l n)) w
      (fun v hv => he v (hs i v hv))).smul_const (e i)
  simp_rw [← hT] at ht'
  rw [e.sum_repr'] at ht'
  simp only [Wall.row_apply]
  exact ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
end
