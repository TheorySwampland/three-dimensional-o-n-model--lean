module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Unique

/-! A one-dose input using only a second *critical* realization.
The test can be made after any further extraction. It mentions no
putative limit law for the second heated row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor

open Critical Collision Filter NonGaussian
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {t η δ : ℝ}
    {u v : ℕ → ℕ} {P Q R : FieldLaw 2}

def Single (h : HeatedLimit ν S p T t u Q P) : Prop :=
  ∀ v : ℕ → ℕ, StrictMono v → ∀ hv : ∀ i, 0 < v i,
    HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) Q →
    ∃ k : ℕ → ℕ, StrictMono k ∧ Match ν S p T t u (v ∘ k) h.pos (fun i => hv (k i))

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hg : Equator.Rigid.Growth ν η) (hT : Tendsto T atTop atTop) (ht : 0 < t)
    (h : HeatedLimit ν S p T t u Q P) (hs : Reheat.Strict (profile P) δ)
    (ha : Single h)

include hν hS hp hg hT ht hs ha

theorem Single.unique (h' : HeatedLimit ν S p T t v Q R) : P = R := by
  obtain ⟨k,hk,hm⟩ := ha v h'.strict h'.pos h'.critical
  have hv : HeatedLimit ν S p T t (v ∘ k) Q R := by
    refine ⟨h'.strict.comp hk,fun i => h'.pos (k i),
      ⟨h'.critical.1.comp hk.tendsto_atTop,fun n f => ?_⟩,
      ⟨h'.heated.1.comp hk.tendsto_atTop,fun n f => ?_⟩⟩
    · exact ⟨(h'.critical.2 n f).1,fun i => (h'.critical.2 n f).2.1 (k i),
        (h'.critical.2 n f).2.2.comp hk.tendsto_atTop⟩
    exact ⟨(h'.heated.2 n f).1,fun i => (h'.heated.2 n f).2.1 (k i),
      (h'.heated.2 n f).2.2.comp hk.tendsto_atTop⟩
  exact hm.unique hν hS hp hg hT ht.le h hv hs

theorem Single.extract (hv : Tendsto v atTop atTop) (hvp : ∀ i, 0 < v i)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hvp i))) Q) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ HeatedLimit ν S p T t (v ∘ k) Q P := by
  obtain ⟨b,hb,hvb⟩ := strictMono_subseq_of_tendsto_atTop hv
  have hc' : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p)
      (reciprocal (v (b i)) (hvp (b i)))) Q :=
    ⟨hc.1.comp hb.tendsto_atTop,fun n f => ⟨(hc.2 n f).1,fun _ => (hc.2 n f).2.1 _,
      (hc.2 n f).2.2.comp hb.tendsto_atTop⟩⟩
  obtain ⟨k,R,hk,h'⟩ := joint_subseq hν hS hp hT ht hvb (fun i => hvp (b i)) hc'
  have he := ha.unique hν hS hp hg hT ht h hs h'
  exact ⟨b ∘ k,hb.comp hk,he.symm ▸ h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor
end
