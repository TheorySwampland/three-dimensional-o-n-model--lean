module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Family
import Mathlib.Tactic.Module

/-! # The leading radial coefficient is primary -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]


variable {F : Section W H} {A : Action W} {δ d : ℝ} {x : W} {z : Point 2}
    {m j : ℕ} {D : W → Prop}

private theorem vanish {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : Action E} {ι : E →ₗᵢ[ℝ] H}
    (u v : Ray.Path R ι) (he : ∀ᶠ t in 𝓝[>] 0, u.val t = t • v.val t) :
    Ray.last R ι u = 0 := by
  apply Subtype.ext
  change (Ray.last R ι u).val = 0
  apply tendsto_nhds_unique (Ray.tendsto_last u)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv := ht.smul (Ray.tendsto_last v)
  rw [zero_smul] at hv
  exact hv.congr' (he.mono fun t h => by simp only [h,map_smul])

private theorem stream_lower (hb : Balanced A δ F) (ha : A.Law) (hp : A.Primary d x)
    (j : ℕ) (i : Fin 3) {t : ℝ} (hg : Good (t • z)) :
    let R := onRange F A δ
    let u := stream F j x z t
    R.K i u = t • ((∑ k, z k • (R.M i k u - stream F j (A.M i k x) z t))
      - z i • R.D u + ((d-δ)*z i) • u) := by
  simp only [stream,map_smul,hb.atom_lower ha hp hg,Pi.smul_apply,smul_eq_mul,
    smul_add,smul_sub,Finset.smul_sum]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro k _
      module
    module
  module

theorem Ready.primary (q : Ready F A δ D j) (h : Family A δ d m F D)
    (hx : D x) (hz : radius z = 1) :
    (charges F A δ).Primary (d+δ-j) (q.value hx hz) := by
  refine ⟨q.eigen h hx hz,fun i => ?_⟩
  let C := Ray.channel (onRange F A δ) (inc F)
  let u := q.path hx hz
  let v := (∑ k, z k • (C.M i k u - q.path (h.rotate hx i k) hz))
    - z i • C.D u + ((d-δ)*z i) • u
  rw [charges,value,Ray.last_K (h.balance.law h.law) h.balance.radial]
  apply vanish _ v
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht
  simpa only [v,C,u,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Finset.sum_apply,Ray.channel_M,Ray.channel_D,Ray.channel_K] using!
      stream_lower h.balance h.law (h.primary hx) j i (good_smul hz ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
