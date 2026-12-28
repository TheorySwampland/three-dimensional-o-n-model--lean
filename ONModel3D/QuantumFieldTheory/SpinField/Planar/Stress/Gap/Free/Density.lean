module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition

/-!
# Separating the two kinds of exceptional translations

A common dilation arbitrarily close to one separates the two finite
exceptional sets. Continuity therefore removes the genericity condition
from the final magnetic word test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Motion

variable {m : ℕ} {p x : Space} {z : Fin m → Space}

structure Admissible (p : Space) (z : Fin m → Space) : Prop where
  injective : Function.Injective z
  first : ∀ i, z i ≠ 0
  pole : ∀ i, z i ≠ -p

def Generic (p : Space) (z : Fin m → Space) : Prop := ∀ i j, z i - z j ≠ p

theorem avoid (x : Space) (hp : p ≠ 0) : ∀ᶠ r in 𝓝[>] (1 : ℝ), r • x ≠ p := by
  by_cases he : x = p
  · subst x
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun h => (show 1 < r from hr).ne' (smul_left_injective ℝ hp
      (h.trans (one_smul ℝ p).symm))
  have ht := (show Continuous (fun r : ℝ => r • x) by fun_prop).tendsto 1
  rw [one_smul] at ht
  exact (ht.eventually_ne he).filter_mono nhdsWithin_le_nhds

theorem Admissible.dilate (h : Admissible p z) (hp : p ≠ 0) :
    ∀ᶠ r in 𝓝[>] (1 : ℝ), Admissible p (r • z) ∧ Generic p (r • z) := by
  have hpole : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∀ i, r • z i ≠ -p :=
    eventually_all.mpr fun i => avoid _ (neg_ne_zero.mpr hp)
  have hd : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∀ i j, r • (z i-z j) ≠ p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => avoid _ hp
  filter_upwards [hpole,hd,self_mem_nhdsWithin] with r hr hu hs
  have hn : r ≠ 0 := (one_pos.trans (show 1 < r from hs)).ne'
  exact ⟨⟨fun _ _ he => h.injective (smul_right_injective Space hn he),
    fun i => smul_ne_zero hn (h.first i),hr⟩,
    fun i j => by simpa only [smul_sub,Pi.smul_apply] using hu i j⟩

theorem Admissible.extend (h : Admissible p z) (hp : p ≠ 0)
    {G : (Fin m → Space) → ℝ} (hc : ContinuousAt G z)
    (he : ∀ y, Admissible p y → Generic p y → G y = 0) : G z = 0 := by
  have ht := (show Continuous (fun r : ℝ => r • z) by fun_prop).tendsto 1
  rw [one_smul] at ht
  have hu := hc.tendsto.comp (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  exact tendsto_nhds_unique hu (tendsto_const_nhds.congr'
    ((h.dilate hp).mono fun _ hh => (he _ hh.1 hh.2).symm))

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
