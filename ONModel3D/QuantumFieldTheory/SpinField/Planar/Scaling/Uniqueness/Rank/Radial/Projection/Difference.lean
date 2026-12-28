module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Split

/-!
# The exact endpoint projection as a difference of heat cutoffs

An orthogonal difference removes all lower levels, including all
descendants below the selected energy.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

open Selection.Threshold Selection.Threshold.Transport Module.End

variable {T : E →L[ℝ] E} {D : Set ℝ}

theorem projection_sum {U V W : Submodule ℝ E}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hs : U = V ⊔ W) (ho : V ≤ Wᗮ) (x : E) :
    U.starProjection x = V.starProjection x + W.starProjection x := by
  have hv := V.starProjection_apply_mem x
  have hw := W.starProjection_apply_mem x
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hs]
    exact Submodule.mem_sup.mpr ⟨_,hv,_,hw,rfl⟩
  intro y hy
  rw [hs] at hy
  obtain ⟨v,hv',w,hw',rfl⟩ := Submodule.mem_sup.mp hy
  have hl := V.starProjection_inner_eq_zero x v hv'
  have hr := W.starProjection_inner_eq_zero x w hw'
  have h₁ := ho hv' _ hw
  have h₂ := inner_eq_zero_symm.mp (ho hv _ hw')
  rw [inner_sub_left] at hl hr
  rw [inner_add_right,inner_sub_left,inner_sub_left,inner_add_left,inner_add_left,h₁,h₂]
  simp only [add_zero,zero_add,hl,hr]

variable {q r L M : ℝ}

abbrev endpoint (T : E →L[ℝ] E) (C : Submodule ℝ E) (L : ℝ) :=
  C ⊓ level T L

theorem endpoint_finite (T : E →L[ℝ] E) (C : Submodule ℝ E) (L : ℝ)
    [FiniteDimensional ℝ (band T L)] : FiniteDimensional ℝ (endpoint T C L) :=
  finiteDimensional_of_le (S₂ := band T L) (inf_le_right.trans (level_le_band le_rfl))

theorem endpoint_acts (hq : q < r) (hm : L < M) (ht : Cut.Heat T)
    (hc : IsClosed (C : Set E)) (hi : ∀ v ∈ C, T v ∈ C)
    (hl : low T C q = layer T C (Iio L)) (hl' : low T C r = layer T C (Iio L))
    (hh : low T C L = low T C M)
    [FiniteDimensional ℝ (band T r)] [FiniteDimensional ℝ (band T L)]
    [FiniteDimensional ℝ (band T M)] [FiniteDimensional ℝ (endpoint T C L)]
    {v : E} (hv : v ∈ C) :
    Cut.Acts T (fun t => cutoff L M t - cutoff q r t) v
      ((endpoint T C L).starProjection v) := by
  let := low_finite T C L
  let : FiniteDimensional ℝ (low T C q) :=
    finiteDimensional_of_le (S₂ := band T r) (inf_le_right.trans (band_mono hq.le))
  have hs : low T C L = low T C q ⊔ endpoint T C L := by
    rw [hl]
    exact low_split ht hi
  have ho : low T C q ≤ (endpoint T C L)ᗮ := by
    have hle : (⨆ d : Iio L, level T d) ≤ (level T L)ᗮ := by
      refine iSup_le fun d => ?_
      exact ht.symmetric.orthogonalFamily_eigenspaces.pairwise
        (Real.exp_lt_exp.mpr (neg_lt_neg (mem_Iio.mp d.property))).ne'
    rw [hl]
    exact fun _ hz _ hu => hle hz.2 _ hu.2
  have he := projection_sum hs ho v
  intro t w hw
  have h₁ := low_acts hm ht hc hi hh hv t w hw
  have h₂ := low_acts hq ht hc hi (hl.trans hl'.symm) hv t w hw
  rw [he,inner_add_left,h₂] at h₁
  rw [sub_mul]
  exact eq_sub_of_add_eq' h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
