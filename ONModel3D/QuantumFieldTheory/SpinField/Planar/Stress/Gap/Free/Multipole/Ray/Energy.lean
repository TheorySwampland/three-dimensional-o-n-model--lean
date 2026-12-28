module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Ray.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Dilation

/-! # The strong radial reading has the shifted dilation energy -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray

open Filter Tier Grading
open scoped ContDiff InnerProductSpace Topology Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : Action E}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : E →ₗᵢ[ℝ] H} {X : Module.End ℝ E}

variable (hr : R.Law) (hb : R.Radial (Jet.pairing E))
    {u : Path R ι} {b : ℝ}

include hr hb

theorem eigen (h : Orbit R ι b u.val) :
    (action R ι).D (last R ι u) = b • last R ι u := by
  let v := (channel R ι).D u - b • u
  have hz (y : E) : ⟪(last R ι v).val,ι y⟫_ℝ = 0 := by
    let f := fun t => ⟪u.val t,y⟫_ℝ
    let g := fun t => (⟪u.val t,R.D y⟫_ℝ - b * f t) / t
    have hd : ∀ᶠ t in 𝓝[>] 0, HasDerivAt f (g t) t :=
      by
        filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht
        exact h.radial y t ht
    have hu : Tendsto f (𝓝[>] 0) (𝓝 ⟪(last R ι u).val,ι y⟫_ℝ) := by
      simpa only [LinearIsometry.inner_map_map] using
        (tendsto_last u).inner (𝕜 := ℝ) (tendsto_const_nhds (x := ι y))
    refine radial_zero hd hu
      (((tendsto_last v).inner (𝕜 := ℝ) (tendsto_const_nhds (x := ι y))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ⟪ι (R.D (u.val t) - b • u.val t),ι y⟫_ℝ =
      t * ((⟪u.val t,R.D y⟫_ℝ - b * ⟪u.val t,y⟫_ℝ) / t)
    rw [LinearIsometry.inner_map_map,inner_sub_left,real_inner_smul_left,
      mul_div_cancel₀ _ (show 0 < t from ht).ne']
    exact congrArg (· - b * ⟪u.val t,y⟫_ℝ)
      (show ⟪R.D (u.val t),y⟫_ℝ = _ from hb.symmetric hr _ _)
  have hv : (last R ι v).val = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp (tendsto_nhds_unique
      ((tendsto_const_nhds (x := (last R ι v).val)).inner (𝕜 := ℝ) (tendsto_last v)) ?_)
    exact tendsto_const_nhds.congr fun _ => (hz _).symm
  rw [last_D hr hb]
  apply sub_eq_zero.mp
  rw [← map_smul,← map_sub]
  exact Subtype.ext hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray
end
