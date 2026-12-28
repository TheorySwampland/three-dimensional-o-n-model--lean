module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Trace

/-! Simultaneous approximation in the common image of all sheets.
Splitting off constant terms allows an arbitrary finite jet to be
preserved in the source coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

open MvPowerSeries IsLocalRing Selection.Valuation
open UniqueCFT.Rigidity.Approx (Conv convergent maximal_variables)

variable {ι β γ κ σ I : Type} [Fintype κ] [Fintype σ] [Fintype I]
    [Fintype β] [Fintype γ] [Fintype ι] {D : Cover ι β γ κ σ}

private theorem split_sum (u : I → Formal ι) (a : I → ℂ) (z : I × ι → Formal ι) :
    (∑ i, (C (a i) + ∑ j, z (i,j) * X j) * u i) =
      ∑ i, C (a i) * u i + ∑ p : I × ι, z p * (X p.2 * u p.1) := by
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc,Fintype.sum_prod_type]

theorem Regular.approximate_sum (h : Regular D) (N : ℕ) (u c : I → Formal ι)
    (hx : ∀ k, Conv (D.sheet k (∑ i, c i * u i)))
    (hu : ∀ k i, Conv (D.sheet k (u i))) :
    ∃ b : I → Formal ι, (∀ i, Conv (b i)) ∧
      (∀ k, D.sheet k (∑ i, c i * u i) = D.sheet k (∑ i, b i * u i)) ∧
      ∀ i, c i - b i ∈ maximalIdeal (Formal ι)^N := by
  induction N generalizing I with
  | zero =>
    obtain ⟨b,hb,he⟩ := h.represent u c hx hu
    exact ⟨b,hb,he,fun i => by simp⟩
  | succ N ih =>
    let a (i : I) := constantCoeff (c i)
    have hm (i : I) : c i - C (a i) ∈ Ideal.span (Set.range X) := by
      rw [← maximal_variables,UniqueCFT.Rigidity.Approx.maximal_iff,map_sub,constantCoeff_C,
        sub_eq_zero]
    choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun _).mp (hm i)
    let z (p : I × ι) := t p.1 p.2
    let v (p : I × ι) : Formal ι := X p.2 * u p.1
    have hc (i : I) : c i = C (a i) + ∑ j, z (i,j) * X j := by
      rw [show (∑ j, z (i,j) * X j) = c i - C (a i) from ht i,add_sub_cancel]
    have hs : (∑ i, c i * u i) = ∑ i, C (a i) * u i + ∑ p, z p * v p := by
      rw [funext hc]
      exact split_sum u a z
    have hz (k : κ) : Conv (D.sheet k (∑ p, z p * v p)) := by
      rw [eq_sub_of_add_eq' hs.symm,map_sub]
      apply (hx k).sub
      rw [map_sum]
      exact Conv.sum _ fun i _ => by
        rw [map_mul,show D.sheet k (C (a i)) = C (a i) from (D.sheet k).commutes _]
        exact (Conv.C _).mul (hu _ _)
    have hv (k : κ) (p : I × ι) : Conv (D.sheet k (v p)) := by
      unfold v
      rw [map_mul]
      exact (h.coordinate _ _).mul (hu _ _)
    obtain ⟨b,hb,he,ha⟩ := ih v z hz hv
    refine ⟨fun i => C (a i) + ∑ j, b (i,j) * X j,
      fun i => (Conv.C _).add (Conv.sum _ fun j _ => (hb _).mul (Conv.X _)),?_,?_⟩
    · intro k
      rw [hs,split_sum,map_add,map_add,he]
    intro i
    rw [hc i,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,pow_succ]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [← sub_mul]
    exact Ideal.mul_mem_mul (ha (i,j))
      ((UniqueCFT.Rigidity.Approx.maximal_iff _).mpr (constantCoeff_X _))

theorem Regular.approximate (h : Regular D) (N : ℕ) {x : Formal ι}
    (hx : ∀ k, Conv (D.sheet k x)) :
    ∃ y : Formal ι, Conv y ∧ (∀ k, D.sheet k x = D.sheet k y) ∧
      x - y ∈ maximalIdeal (Formal ι)^N := by
  obtain ⟨b,hb,he,ha⟩ := h.approximate_sum N (fun _ : Unit => 1) (fun _ => x)
    (fun k => by simpa using hx k) (fun k _ => by rw [map_one]; exact Conv.one)
  exact ⟨b (),hb (),fun k => by simpa using he k,ha ()⟩

theorem Regular.extended (h : Regular D) : Branch.Extended D.ideal := by
  refine le_antisymm Ideal.map_comap_le fun x hx => ?_
  have hx' (k : κ) : D.sheet k x = 0 := Ideal.mem_iInf.mp hx k
  apply mem_of_adic
  intro N
  obtain ⟨y,hy,he,ht⟩ := h.approximate N (x := x) fun k => hx' k ▸ Conv.zero
  have hm : y ∈ D.ideal := Ideal.mem_iInf.mpr fun k => (he k).symm.trans (hx' k)
  exact ⟨_,Ideal.mem_map_of_mem (inclusion ι) (show (⟨y,hy⟩ : convergent ι) ∈
    D.ideal.comap (inclusion ι) from hm),ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
end
