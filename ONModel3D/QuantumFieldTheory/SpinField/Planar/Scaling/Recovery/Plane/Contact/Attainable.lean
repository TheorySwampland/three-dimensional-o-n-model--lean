module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Localization

/-! The bulk vectors with strong realizations form a closed space.
No separability is needed for this direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Filter Set Submodule
open UniqueCFT.Entropy.Kosaki (GermRecovery projection_best)
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def attainable (J : E →ₗᵢ[ℝ] H) (Q : ℕ → Submodule ℝ H) : Submodule ℝ E where
  carrier := {x | ∃ u : ℕ → H, (∀ n, u n ∈ Q n) ∧ Tendsto u atTop (𝓝 (J x))}
  zero_mem' := ⟨fun _ => 0,fun n => (Q n).zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨u,hu,ht⟩ ⟨v,hv,hs⟩
    exact ⟨fun n => u n + v n,fun n => (Q n).add_mem (hu n) (hv n),
      by rw [map_add]; exact ht.add hs⟩
  smul_mem' := by
    rintro c x ⟨u,hu,ht⟩
    exact ⟨fun n => c • u n,fun n => (Q n).smul_mem c (hu n),
      by rw [map_smul]; exact ht.const_smul c⟩

variable {J : E →ₗᵢ[ℝ] H} {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]

theorem realizable {x : E} :
    x ∈ attainable J Q ↔
    Tendsto (fun n => (Q n).starProjection (J x)) atTop (𝓝 (J x)) := by
  constructor
  · rintro ⟨u,hu,ht⟩
    rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => projection_best (J x) (hu n)) ht
  intro h
  exact ⟨_,fun n => (Q n).starProjection_apply_mem _,h⟩

theorem recovery {P : Submodule ℝ E} :
    GermRecovery J P Q ↔ P ≤ attainable J Q :=
  ⟨fun h x hx => realizable.mpr (h x hx),fun h _ hx => realizable.mp (h hx)⟩

theorem attainable_closed (J : E →ₗᵢ[ℝ] H) (Q : ℕ → Submodule ℝ H)
    [∀ n, (Q n).HasOrthogonalProjection] :
    IsClosed (attainable J Q : Set E) := by
  refine isClosed_of_closure_subset fun x hx => realizable.mpr ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx _ (half_pos hε)
  obtain ⟨u,hu,ht⟩ := hy
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n hn
  have he : dist (J y) (J x) < ε / 2 := by rw [J.dist_map,dist_comm]; exact hd
  exact (projection_best (J x) (hu n)).trans_lt
    ((dist_triangle _ (J y) _).trans_lt ((add_lt_add hn he).trans_eq (add_halves ε)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
