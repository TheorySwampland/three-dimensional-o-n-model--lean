module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Ray.Orbit

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Difference

/-! # The single radial reading controls every finite charge word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray

open Filter Tier Grading
open scoped ContDiff InnerProductSpace Topology Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : Action E}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : E →ₗᵢ[ℝ] H} {u : ℝ → E} {b : ℝ} {X : Module.End ℝ E}

def Arrives (ι : E →ₗᵢ[ℝ] H) (u : ℝ → E) : Prop :=
  ∃ x, Tendsto (fun r => ι (u r)) (𝓝[>] 0) (𝓝 x)

private theorem product_tendsto :
    Tendsto (fun z : ℝ × ℝ => 2*(z.1*z.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have h : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((h.comp tendsto_fst).mul (h.comp tendsto_snd)).const_mul (2:ℝ)
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually self_mem_nhdsWithin] with z hz hw
  exact mul_pos two_pos (mul_pos hz hw)

theorem Orbit.limit_of_pair (h : Orbit R ι b u) (hr : R.Law)
    (hb : R.Radial (Jet.pairing E)) (hw : Word R X)
    {a : ℝ} (hl : Tendsto (fun r => ⟪X (u r),X (u (1/2))⟫_ℝ) (𝓝[>] 0) (𝓝 a)) :
    Arrives ι (fun r => X (u r)) := by
  refine cauchy_map_iff_exists_tendsto.mp
    (Insertion.Radial.Gram.cauchy_of_inner ((hl.comp product_tendsto).congr' ?_))
  have ht := Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [tendsto_fst.eventually ht,tendsto_snd.eventually ht] with z hz hw'
  rw [LinearIsometry.inner_map_map]
  exact (h.transport hr hb hw hz hw').symm

theorem Orbit.all (h : Orbit R ι b u) (hr : R.Law) (hb : R.Radial (Jet.pairing E))
    {a : ℝ} (hl : Tendsto (fun r => ⟪u r,u (1/2)⟫_ℝ) (𝓝[>] 0) (𝓝 a))
    (X : Module.End ℝ E) (hx : Word R X) :
    Arrives ι (fun r => X (u r)) := by
  obtain ⟨y,hy⟩ := h.limit_of_pair hr hb .one hl
  obtain ⟨Y,_,had⟩ := hx.adjoint hr hb
  have hu : Tendsto (fun r => ι (u r)) (𝓝[>] 0) (𝓝 y) := hy
  refine h.limit_of_pair hr hb hx (a := ⟪y,ι (Y (X (u (1/2))))⟫_ℝ) ?_
  simpa only [LinearIsometry.inner_map_map,had] using
    hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ι (Y (X (u (1/2))))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray
end
