module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Spatial
import Mathlib.Analysis.Normed.Group.Tannery

/-! Under a common polynomial bound on finite cubes, convergence
on each fixed word implies convergence in the test dual norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test

open Filter Reference Meet Meet.Reading Finset
open scoped Topology

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {ι : Type*} {l : Filter ι} {u : ι → Dual A} {d : Dual A} {a : ℕ} {C : ℝ}

theorem block_sum (d : Dual A) (n : ℕ) :
    block d n = ∑ x : ↥(cubes.box n) → A,
      d ((tests A).word (cubes.box n) x) • ContinuousLinearMap.proj x := by
  apply ContinuousLinearMap.ext
  intro f
  rw [block_apply,Tests.expand,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem block_limit
    (h : ∀ S x, Tendsto (fun s => u s ((tests A).word S x)) l (𝓝 (d ((tests A).word S x))))
    (n : ℕ) : Tendsto (fun s => block (u s) n) l (𝓝 (block d n)) := by
  simp only [block_sum]
  exact tendsto_finsetSum _ fun x _ => (h _ x).smul_const _

theorem zero_limit (hb : ∀ᶠ s in l, Spatial (u s) a C)
    (h : ∀ n, Tendsto (fun s => block (u s) n) l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  have hs := (Test.summable a).mul_left (C * 2 ^ a)
  have ht : Tendsto (fun s => ∑' n, portion (u s) n) l (𝓝 (∑' _n : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun n => ?_) ?_
    · simpa only [portion,norm_zero,zero_div] using (h (n+1)).norm.div_const (weight n)
    filter_upwards [hb] with s hu n
    rw [Real.norm_of_nonneg (portion_nonneg _ _)]
    exact hu.bound n
  have he := (h 0).norm.add ht
  rw [norm_zero,tsum_zero,add_zero] at he
  exact squeeze_zero_norm' (hb.mono fun _ hs => norm_bound hs.summable) he

theorem limit (hb : ∀ᶠ s in l, Spatial (u s) a C)
    (h : ∀ S x, Tendsto (fun s => u s ((tests A).word S x)) l (𝓝 (d ((tests A).word S x)))) :
    Tendsto u l (𝓝 d) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hd : Spatial d a C := fun n =>
    le_of_tendsto (block_limit h n).norm (hb.mono fun _ hu => hu n)
  rw [← tendsto_sub_nhds_zero_iff]
  refine zero_limit (hb.mono fun _ hu => hu.sub hd) (fun n => ?_)
  change Tendsto (fun s => block (u s) n - block d n) l (𝓝 0)
  simpa only [sub_self] using (block_limit h n).sub (tendsto_const_nhds (x := block d n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test
end
