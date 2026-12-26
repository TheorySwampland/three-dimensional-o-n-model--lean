module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Family

/-! The panel of all terminal intervals for a screened protocol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Endpoint Report
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m r : ℕ} {A s w Y τ γ C c v d e : ℝ} {I : Type} [Fintype I]

open Ladder (Walk)
open Ladder.Walk (Entry)
open Ladder.Insert (Scale)

variable {S : Finset Site} {P : Protocol ↥S K} (𝒯 : Test i j ν R L J A P I)

variable {𝒯}

theorem restore (ht : J = lastOrder A R) (hj : 0 < J) (hm : 2*J ≤ m)
    (hf : ∀ y, count P.site y K = m)
    (a : Index 𝒯 m) (k : Fin K) (h₁ : lo 𝒯 a ≤ k.val) (h₂ : k.val < hi 𝒯 a)
    (x : Entry ↥S) (hx : x ∈ select 𝒯 a) :
    alive P.site m x.2 (k.val+1) ≤ 4 * alive P.site m x.2 (hi 𝒯 a) := by
  obtain ⟨hr,b,hb,hx⟩ := hx
  have h₀ : 0 < m := by omega
  have hu := (mem_Icc.mp a.1.property).2
  rcases hu.eq_or_lt with h | h
  · have hc : fine P.site m J ⊆ (mesh 𝒯 m a.1.val).cut := by
      simp only [mesh,ite_eq_left h]
      exact subset_union_right
    have h₃ := fine_survival hf hj hm hc a.2 k h₁ h₂
    rcases x with ⟨r,x⟩
    have he : r = J := hr.trans h
    subst r
    exact h₃ x
  · have h₃ := hr.trans_lt (h.trans_eq ht)
    rw [behind_survival b x.2 hx h₃ ((Nat.succ_le_of_lt h₂).trans (hb.2.2.trans (Nat.le_succ _))) h₀,
      behind_survival b x.2 hx h₃ (hb.2.2.trans (Nat.le_succ _)) h₀]
    norm_num

/-- The column and pair weights use the same geometry. -/
def slabScale (s w : ℝ) (R : ℕ) (hA : 0 ≤ A) (hL : 1 ≤ L) (hv : 0 < v) :
    Scale ↥(slab s w R) where
  A := A
  L := L
  T := R
  v := v
  height := fun x => (x.val 0).toNat
  A_nonneg := hA
  one_le := hL
  v_pos := hv
  height_le := fun x => Int.toNat_le.mpr ((mem_slab.mp x.property).1 0).2

variable {P' : Protocol ↥(slab s w R) K} {step : ↥(slab s w R) × Fin m ≃ Fin K}
  {𝒰 : Test i j ν R L J A P' I}

def panel (hA : 0 ≤ A) (hL : 1 ≤ L) (hv : 0 < v)
    (hJ : L ≤ J) (ht : J = lastOrder A R) (hm : 2*J ≤ m)
    (h : Faces P' (signal i j _) ν.toMeasure step R Y τ γ c C) (hc : Joint.Cover 𝒰 d e) :
    One.Panel P'.site m J (slabScale s w R hA hL hv) (Index 𝒰 m) where
  lo := lo 𝒰
  hi := hi 𝒰
  select := select 𝒰
  order := fun a => a.1.val
  edge := edge 𝒰
  bounds := fun a => ⟨(ordered 𝒰 a).1.le,(ordered 𝒰 a).2⟩
  rank := fun _ _ hx => hx.1
  unique := unique 𝒰
  recover := restore ht (hL.trans hJ) hm (count_faces h.site)
  cover := by
    intro k hk a ha hw hn
    obtain ⟨_,b,hb,hs,hu,hx⟩ := missed hA hL hJ ht h hc (fun x => (x.val 0).toNat) (fun _ => rfl)
      k a ha (v := v) hw hn
    obtain ⟨u,hk',huse⟩ := usable_of_step (m := m) 𝒰 k hk b hs hu
    exact ⟨u,hk',hb.symm.trans huse.1,b,huse,hx⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
