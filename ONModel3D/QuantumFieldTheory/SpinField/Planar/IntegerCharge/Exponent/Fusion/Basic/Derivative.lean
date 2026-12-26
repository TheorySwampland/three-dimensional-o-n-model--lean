module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Separation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Permutation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Tags

/-! A single neighborhood of the compact set works for all sufficiently
small displacements. On this neighborhood the split kernel is the spin
reading, so all center derivatives agree, even at the boundary of the set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Filter QFTInfra.Foundation
open scoped Topology

variable {A : Spin} {α : ℝ} {K : Kernel}

theorem split_compact {n m : ℕ} {p : Fin n → Sign} {q : Fin m → Sign}
    {D : Set (Config 2 n × Config 2 m)} (hD : IsCompact D)
    (hs : ∀ u ∈ D, (Word.mk n m p q u.1 u.2).Separated) :
    ∀ᶠ h in shrinking m, ∀ u ∈ D, ∀ᶠ v in 𝓝 u,
      ((Word.mk n m p q v.1 v.2).split h).Separated := by
  have hall : ∀ᶠ a in (𝓝ˢ D) ×ˢ shrinking m,
      ((Word.mk n m p q a.1.1 a.1.2).split a.2).Separated :=
    hD.mem_nhdsSet_prod_of_forall fun u hu => split_local (hs u hu)
  exact (tendsto_prod_swap.eventually hall).curry.mono fun _ hh _ hu =>
    hh.filter_mono (nhds_le_nhdsSet hu)

theorem read_split (hl : PairLimit A α K) (w : Word) (h : Config 2 w.m)
    (hs : (w.split h).Separated) : read A α w h = (weight α h : ℂ) * K (w.split h) := by
  have hi : Function.Injective (Fin.append (Fin.append w.x w.y) (w.y+h)) :=
    (Fin.append_injective_iff.mp hs).1
  rw [read, emit, ← tags_append, ← tags_append, Word.split, spin_identity hl _ _ hi]

theorem smooth (hl : PairLimit A α K)
    (hd : ∀ (n m : ℕ) (p : Fin n → Sign) (q : Fin m → Sign)
      (D : Set (Config 2 n × Config 2 m)), IsCompact D →
      let word := fun u : Config 2 n × Config 2 m => Word.mk n m p q u.1 u.2
      (∀ u ∈ D, (word u).Separated) → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun h : Config 2 m => iteratedFDeriv ℝ k (fun u => read A α (word u) h))
          (iteratedFDeriv ℝ k (K ∘ word)) (shrinking m) D) :
    SmoothFusion K α := by
  intro n m p q D hD word hs k
  refine (hd n m p q D hD hs k).congr ?_
  filter_upwards [split_compact hD hs] with h hh
  intro u hu
  have he : (fun v => read A α (word v) h) =ᶠ[𝓝 u]
      (fun v => (weight α h : ℂ) * K ((word v).split h)) :=
    (hh u hu).mono fun v hv => read_split hl (word v) h hv
  exact (he.iteratedFDeriv ℝ k).self_of_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
