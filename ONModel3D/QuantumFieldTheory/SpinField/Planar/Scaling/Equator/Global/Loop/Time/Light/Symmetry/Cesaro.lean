module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Input
public import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Convex.Combination

/-! # A common fixed point in the closed convex hull of a compact orbit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X}

private theorem fixed (hc : IsCompact K) (hk : Convex ℝ K) (hn : K.Nonempty)
    (A : X →L[ℝ] X) (ha : MapsTo A K K) :
    ∃ x ∈ K, A x = x := by
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hn (A.continuous.sub continuous_id).norm.continuousOn
  refine ⟨x,hx,?_⟩
  by_contra hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n,hn⟩ := exists_nat_gt (Metric.diam K / ‖A x-x‖)
  have hn₀ : 0 < (n:ℝ) := (div_nonneg Metric.diam_nonneg hpos.le).trans_lt hn
  let v := fun i : ℕ => A^[i] x
  let y := ∑ i ∈ Finset.range n, (n:ℝ)⁻¹ • v i
  have hy : y ∈ K := by
    refine hk.sum_mem (t := Finset.range n) (w := fun _ => (n:ℝ)⁻¹) (z := v) (fun _ _ => inv_nonneg.mpr hn₀.le) ?_ (fun i _ => ha.iterate i hx)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_inv_cancel₀ hn₀.ne']
  have he : A y - y = (n:ℝ)⁻¹ • (v n - x) := by
    have hs (i : ℕ) : A (v i) = v (i+1) := (Function.iterate_succ_apply' _ i x).symm
    simp only [y,map_sum,map_smul,hs,← Finset.sum_sub_distrib,← smul_sub,
      ← Finset.smul_sum,Finset.sum_range_sub]
    rfl
  have hmin : ‖A x - x‖ ≤ ‖A y - y‖ := hm hy
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le),
    le_inv_mul_iff₀ hn₀,← dist_eq_norm (v n) x] at hmin
  exact ((div_lt_iff₀ hpos).mp hn).not_ge
    (hmin.trans (Metric.dist_le_diam_of_mem hc.isBounded (ha.iterate n hx) hx))

/-- A commuting family of continuous linear actions has a common fixed
point in every compact convex invariant set. Finite families are handled
one action at a time by taking averages of its iterates. -/
theorem fixed_on {ι : Type*} (hc : IsCompact K) (hk : Convex ℝ K) (hn : K.Nonempty)
    (A : ι → X →L[ℝ] X) (ha : ∀ i, MapsTo (A i) K K)
    (hcomm : ∀ i j x, A i (A j x) = A j (A i x)) :
    ∃ x ∈ K, ∀ i, A i x = x := by
  classical
  let F (i : ι) : Set X := {x | A i x = x}
  have hf (i : ι) : IsClosed (F i) := isClosed_eq (A i).continuous continuous_id
  suffices he : ∀ s : Finset ι, (K ∩ ⋂ i ∈ s, F i).Nonempty by
    obtain ⟨x,hx,h⟩ := hc.inter_iInter_nonempty F hf he
    exact ⟨x,hx,fun i => mem_iInter.mp h i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hn
  | @insert i s _ ih =>
    have hc' := hc.inter_right (isClosed_iInter fun j => isClosed_iInter fun _ : j ∈ s => hf j)
    have hk' : Convex ℝ (⋂ j ∈ s, F j) := by
      intro x hx y hy a b _ _ _
      refine mem_iInter₂.mpr fun j hj => ?_
      change A j (a • x + b • y) = _
      have hx' : A j x = x := mem_iInter₂.mp hx j hj
      have hy' : A j y = y := mem_iInter₂.mp hy j hj
      rw [map_add,map_smul,map_smul,hx',hy']
    have hm : MapsTo (A i) (K ∩ ⋂ j ∈ s, F j) (K ∩ ⋂ j ∈ s, F j) := by
      rintro x ⟨hx,h⟩
      refine ⟨ha i hx,mem_iInter₂.mpr fun j hj => ?_⟩
      have h' : A j x = x := mem_iInter₂.mp h j hj
      change A j (A i x) = A i x
      rw [hcomm j i,h']
    obtain ⟨x,⟨hx,h⟩,hi⟩ := fixed hc' (hk.inter hk') ih (A i) hm
    refine ⟨x,hx,mem_iInter₂.mpr fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact mem_iInter₂.mp h j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
