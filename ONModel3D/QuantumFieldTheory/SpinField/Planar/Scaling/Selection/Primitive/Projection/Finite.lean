module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Cover
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finitely many traces detect the entire joint kernel. A second
Noetherian argument on the base then yields a finite set of generators
chosen from any prescribed subset of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

private theorem finite_family {U V : Type} (S : Type) [CommRing S] [AddCommGroup V]
    [Module S V] [IsNoetherian S V] (v : U → V) :
    ∃ (J : Type) (_ : Fintype J) (b : J → U), ∀ x, ∃ c : J → S, v x = ∑ j, c j • v (b j) := by
  classical
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := S) (Set.range v)).mp (IsNoetherian.noetherian _)
  choose b hb using fun j : s => hs j.property
  have hr : Set.range (fun j : s => v (b j)) = (s : Set V) := by
    simp only [hb]
    exact Set.ext fun x => ⟨fun ⟨j,hj⟩ => hj ▸ j.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  refine ⟨s,inferInstance,b,fun x => ?_⟩
  have hm : v x ∈ Submodule.span S (Set.range (fun j : s => v (b j))) := by
    rw [hr,← he]
    exact Submodule.subset_span (Set.mem_range_self x)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  exact ⟨c,hc.symm⟩

variable {ι β γ κ : Type} [Fintype κ] [Fintype γ]
    (A : κ → Formal ι →ₐ[ℂ] Formal γ)

theorem finite_separation :
    ∃ (J : Type) (_ : Fintype J) (b : J → Formal ι), ∀ x,
      (∀ j, (∑ k, A k (x * b j)) = 0) → ∀ k, A k x = 0 := by
  have : IsDomain (Formal γ) := NoZeroDivisors.to_isDomain _
  have : CharZero (Formal γ) := charZero_of_injective_ringHom
    (MvPowerSeries.C (σ := γ) (R := ℂ)).injective
  obtain ⟨J,_,b,hb⟩ := finite_family (Formal γ) (fun x k => A k x)
  refine ⟨J,inferInstance,b,fun x h => ?_⟩
  apply trace_separates (fun k => (A k).toRingHom)
  intro y
  obtain ⟨c,hc⟩ := hb y
  have he (k : κ) : A k y = ∑ j, c j * A k (b j) := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc k
  change (∑ k, A k (x*y)) = 0
  simp only [map_mul,he,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have ht := congrArg (c j * ·) (h j)
  rw [mul_zero,Finset.mul_sum] at ht
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) ht
  rw [map_mul,mul_left_comm]

variable [Fintype β] (u : Formal β →ₐ[ℂ] Formal ι) (v : Formal β →ₐ[ℂ] Formal γ)

theorem basis_for (hc : ∀ k x, A k (u x) = v x)
    (ht : ∀ x, ∃ p, v p = ∑ k, A k x) (s : Set (Formal ι)) :
    ∃ (J : Type) (_ : Fintype J) (b : J → Formal ι), (∀ j, b j ∈ s) ∧
      ∀ x ∈ s, ∃ c : J → Formal β, ∀ k, A k x = ∑ j, v (c j) * A k (b j) := by
  choose t he using ht
  obtain ⟨L,_,w,hw⟩ := finite_separation A
  obtain ⟨J,_,b,hb⟩ := finite_family (Formal β) (fun x : s => fun l => t (x.val * w l))
  refine ⟨J,inferInstance,fun j => (b j).val,fun j => (b j).property,fun x hx => ?_⟩
  obtain ⟨c,hq⟩ := hb ⟨x,hx⟩
  let y := ∑ j, u (c j) * (b j).val
  have hy (k : κ) : A k y = ∑ j, v (c j) * A k (b j).val := by
    simp only [y,map_sum,map_mul,hc]
  have hz (k : κ) : A k (x-y) = 0 := by
    apply hw
    intro l
    have hd : t (x * w l) = ∑ j, c j * t ((b j).val * w l) := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hq l
    have hp := congrArg v hd
    simp only [he,map_sum,map_mul,Finset.mul_sum] at hp
    rw [Finset.sum_comm] at hp
    simp only [sub_mul,map_sub,map_mul,hy,Finset.sum_sub_distrib,sub_eq_zero,Finset.sum_mul,
      mul_assoc]
    exact hp
  exact ⟨c,fun k => (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (hz k))).trans (hy k)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
end
