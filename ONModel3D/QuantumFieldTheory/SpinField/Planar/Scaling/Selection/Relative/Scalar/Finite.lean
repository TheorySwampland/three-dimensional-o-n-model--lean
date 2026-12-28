module

public import UniqueCFT.Analysis.Rigidity.Arc.Compact
public import UniqueCFT.Analysis.Rigidity.Arc.Reading
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Linear equations in a possibly infinite table of readings.
Each row uses finitely many entries and each entry lies in one
finite-dimensional real space. Only the scalar residuals need
converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Scalar

open Module Filter MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet read_box QuotientRing linear_compact)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_surjective read_tail)
open scoped Topology

theorem finite_ring {ι : Type} [Fintype ι] (F : ι → MvPowerSeries ι ℝ) (M : ℕ) :
    FiniteDimensional ℝ (QuotientRing ι F M) := by
  classical
  let S := Jet.box ι M
  let m (d : ↥S) := ∏ i, read F M (X i) ^ d.val i
  let T : (↥S → ℝ) →ₗ[ℝ] QuotientRing ι F M := ∑ d, (LinearMap.proj d).smulRight (m d)
  apply Module.Finite.of_surjective T
  intro x
  obtain ⟨p,rfl⟩ := read_surjective F M x
  refine ⟨fun d => coeff d.val p,?_⟩
  conv_rhs => rw [read_box (read F M) (read_tail F M)]
  rw [← Finset.sum_attach (Jet.box ι M),Finset.attach_eq_univ]
  simp only [T,m,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  exact Finset.sum_congr rfl fun d _ => Algebra.smul_def (coeff d.val p) (m d)

variable {J α V : Type} [AddCommGroup V] [Module ℝ V]

private theorem finite_rows (T : J → Dual ℝ V) (b : J → ℝ)
    (w : ℕ → V) (h : ∀ j, Tendsto (fun s => T j (w s)) atTop (𝓝 (b j)))
    (s : Finset J) : ∃ v, ∀ j ∈ s, T j v = b j := by
  classical
  let P := LinearMap.pi fun j : ↥s => T j.val
  let u := fun j : ↥s => b j.val
  have ht : Tendsto (fun k => P (w k)) atTop (𝓝 u) :=
    tendsto_pi_nhds.mpr fun j => h j.val
  have hu : u ∈ LinearMap.range P :=
    (LinearMap.range P).isClosed_of_finiteDimensional.mem_of_tendsto ht
      (Eventually.of_forall fun k => ⟨w k,rfl⟩)
  obtain ⟨v,hv⟩ := hu
  exact ⟨v,fun j hj => congrFun hv ⟨j,hj⟩⟩

theorem recover [FiniteDimensional ℝ V] (T : J → Dual ℝ (α → V)) (b : J → ℝ)
    (hs : ∀ j, ∃ s : Finset α, ∀ z : α → V, (∀ i ∈ s, z i = 0) → T j z = 0)
    (w : ℕ → α → V) (h : ∀ j, Tendsto (fun s => T j (w s)) atTop (𝓝 (b j))) :
    ∃ v, ∀ j, T j v = b j := by
  classical
  let I := Fin (finrank ℝ V)
  let e : V ≃ₗ[ℝ] (I → ℝ) := (finBasis ℝ V).equivFun
  let P := LinearMap.pi fun a : α => e.symm.toLinearMap.comp
    (LinearMap.pi fun i : I => LinearMap.proj (R := ℝ) (φ := fun _ : α × I => ℝ) (a,i))
  have hs' (j : J) : ∃ s : Finset (α × I), ∀ z : α × I → ℝ,
      (∀ i ∈ s, z i = 0) → (T j).comp P z = 0 := by
    obtain ⟨s,h₀⟩ := hs j
    refine ⟨s ×ˢ Finset.univ,fun z hz => h₀ _ fun a ha => ?_⟩
    change e.symm (fun i => z (a,i)) = 0
    rw [show (fun i => z (a,i)) = 0 from funext fun i =>
      hz (a,i) (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩),map_zero]
  let x := fun k (p : α × I) => e (w k p.1) p.2
  have hx (k : ℕ) : P (x k) = w k := funext fun a => e.symm_apply_apply (w k a)
  have ht (j : J) : Tendsto (fun s => (T j).comp P (x s)) atTop (𝓝 (b j)) := by
    simp only [LinearMap.comp_apply,hx]
    exact h j
  obtain ⟨v,hv⟩ := linear_compact (V := fun _ : J => ℝ) (fun j => (T j).comp P) b hs'
    (finite_rows _ _ x ht)
  exact ⟨P v,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Scalar
end
