module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling.Fine

/-! The slab conditions need checking only at the base configuration. All later shifts stay inside their own slabs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling

open Finset

open Touch (Choice)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open MeasureTheory

variable {ι Λ α : Type} [DecidableEq ι] [Fintype Λ] [DecidableEq Λ] [DecidableEq α]
  {R : Insert.Rule Λ α} {M : Sheet.Motion R} {hit : Λ → Finset ι}
  {D A H : Finset ι} {x : Choice R → ι → Site} {o : Choice R} {v : Normal}
  {L V : Λ → ℤ} {r g : ℕ} {p : ℤ} {y : ι → Site}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def zero [Zero α] (R : Insert.Rule Λ α) (h : ∀ a, 0 ∈ R.nodes a) : Choice R :=
  ⟨0,Fintype.mem_piFinset.2 h⟩

omit [Fintype Λ] [DecidableEq Λ] [DecidableEq α] in
theorem plane (h : Block.Gap D A p g y) (h₀ : r ≤ g) (i : ι) (hi : i ∈ D) :
    p + r ≤ y i 0 ∨ y i 0 ≤ p - r := by
  by_cases ha : i ∈ A
  · have := (h i hi).1 ha
    omega
  · have := (h i hi).2 ha
    omega

structure Clear (hit : Λ → Finset ι) (D H : Finset ι) (y : ι → Site)
    (v : Normal) (L V : Λ → ℤ) (G : Λ → ℕ) (r : ℕ) : Prop where
  interval : ∀ a, L a ≤ V a
  contain : ∀ a, ∀ k ∈ hit a, L a ≤ v.ht (y k) ∧ v.ht (y k) ≤ V a
  apart : ∀ a b, a ≠ b →
    V a + G a + 4*r ≤ L b - G b ∨ V b + G b + 4*r ≤ L a - G a
  other : ∀ a, ∀ k ∈ D, k ∉ H →
    v.ht (y k) + 4*r ≤ L a - G a ∨ V a + G a + 4*r ≤ v.ht (y k)

theorem Clear.plan (h : Clear hit D H y v L V M.gap r) (hr : IsReflectionPositiveState ν.toMeasure)
    (hy : x o = y)
    (hne : H.Nonempty) (hsub : H ⊆ D) (hfr : H ⊆ A)
    (hd : ∀ a b, a ≠ b → Disjoint (hit a) (hit b))
    (hi : Sheet.Incidence R hit H) (hc : ∀ k ∈ H, ∃ a, k ∈ hit a)
    (hm : ∀ z a, ∀ k ∈ hit a, x z k = y k + M.shift a (z.val a))
    (hf : ∀ z, ∀ k ∈ D, k ∉ H → x z k = y k)
    (hp : ∀ z, ∀ k ∈ D, p + r ≤ x z k 0 ∨ x z k 0 ≤ p - r)
    (hg : 1 ≤ g) (hgap : Block.Gap (D \ H) A p g y)
    (hv : Cumulant.Model.IsFace v) (ho : ∀ a, 0 < M.order a)
    (hs : ∀ a, Source.gain * M.radius a ≤ M.gap a)
    (hpos : ∀ a, 0 < M.gap a) (hsm : ∀ a, 2*r ≤ M.gap a)
    (hbox : ∀ a, ∀ z ∈ R.nodes a, M.shift a z ∈ Table.Smooth.box (M.radius a))
    (hw : ∀ a, ∀ k ∈ hit a, ∀ j ∈ hit a, k ≠ j → ¬ Cumulant.Near r (y k) (y j)) :
    Bundle.Plan M hit D A H x o v L V p r g := by
  subst y
  refine ⟨hne,hsub,hfr,hd,hi,hc,hm,hf,hp,hg,hgap,hv,ho,hs,hpos,hsm,hbox,h.interval,
    h.contain,h.apart,?_,hw⟩
  intro z a k hk ha
  by_cases hk' : k ∈ H
  · obtain ⟨b,hb⟩ := hc k hk'
    have hne : a ≠ b := fun e => ha (e ▸ hb)
    have hl := h.apart a b hne
    obtain ⟨hf₁,hf₂⟩ := h.contain b k hb
    have ht := Source.box_height (hv.steep hr)
      (hbox b _ (Fintype.mem_piFinset.1 z.property b))
    have hh := hs b
    unfold Source.gain at hh
    have hsmall : 6 * (M.radius b:ℤ) ≤ M.gap b := by
      exact_mod_cast (show (6:ℝ)*M.radius b ≤ M.gap b from by linarith [Nat.cast_nonneg (α := ℝ) (M.radius b)])
    rw [hm z b k hb,map_add]
    have := abs_le.1 ht
    omega
  · rw [hf z k hk hk']
    exact h.other a k hk hk'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling
end
