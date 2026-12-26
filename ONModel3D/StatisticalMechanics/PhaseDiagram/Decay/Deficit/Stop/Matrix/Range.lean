module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Group
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Collect

/-! Covering all terminal rows by the test intervals with additional cuts at the top order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P : Protocol ↥(slab s w R) K} {ι : Type} {𝒯 : Test i j ν R L J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}

namespace Setup

variable {E : Setup 𝒯 g m v}

variable {Y τ γ c C d₀ e : ℝ} {step : ↥(slab s w R) × Fin m ≃ Fin K}

abbrev mesh (𝒯 : Test i j ν R L J A P ι) (m : ℕ) (b : ι) :=
  Slice.extra P.site m J (𝒯.order b)

abbrev Index (𝒯 : Test i j ν R L J A P ι) (m : ℕ) :=
  (b : ι) × (mesh 𝒯 m b).Index

def lo (a : Index 𝒯 m) := max (𝒯.start a.1).val a.2.val

def hi (a : Index 𝒯 m) :=
  min (𝒯.stop a.1).val ((mesh 𝒯 m a.1).next a.2 - 1)

def rows (𝒯 : Test i j ν R L J A P ι) (b : ι) :=
  family (slab s w R) A R (𝒯.mirror b) (𝒯.order b)

def rangeTest (𝒯 : Test i j ν R L J A P ι) (m : ℕ) (a : Index 𝒯 m) :
    Fin K × Cell J K ↥(slab s w R) → Prop :=
  Board.select (rows 𝒯 a.1) (lo a) (hi a)

theorem covered (E : Setup 𝒯 g m v)
    (h : Faces P (signal i j _) ν.toMeasure step R Y τ γ c C)
    [Fintype ι] (hc : Cover 𝒯 d₀ e) (I : Mark R) :
    E.board.Covers I (rangeTest 𝒯 m) := by
  intro k a ha hw hn
  have hw' : coef P.site m A L R (fun x => (x.val 0).toNat) v a ≠ 0 :=
    (ite_ne_right_iff.mp hw).2
  obtain ⟨_,b,hb,hl,hu,hg⟩ := Slice.missed (zero_le_one.trans E.high)
    ((by decide : 1 ≤ 10).trans E.first) E.trunc E.last h hc _ (fun _ => rfl) k a ha hw' hn
  obtain ⟨t,h₁,h₂⟩ := (mesh 𝒯 m b).covered k
  exact ⟨⟨b,t⟩,max_le hl h₁,le_min hu (Nat.le_sub_one_of_lt h₂),hb.symm,hg⟩

theorem stay (E : Setup 𝒯 g m v) (hm : ∀ x, count P.site x K = m) (a : Index 𝒯 m)
    (k : Fin K) (hk : lo a ≤ k.val) (hk' : k.val ≤ hi a)
    (x : Entry ↥(slab s w R)) (hx : x ∈ rows 𝒯 a.1) :
    alive P.site m x.2 (k.val+1) ≤ 4 * alive P.site m x.2 (hi a+1) := by
  have hJ := (by decide : 0 < 10).trans_le (E.first.trans E.trunc)
  have h₁ := (𝒯.range a.1).2
  have h₂ : hi a ≤ (𝒯.stop a.1).val := min_le_left _ _
  have h₃ : hi a + 1 ≤ (mesh 𝒯 m a.1).next a.2 :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt
      ((Nat.zero_le _).trans_lt ((mesh 𝒯 m a.1).below a.2)) one_pos))
  rcases h₁.eq_or_lt with h₁ | h₁
  · have hm' : Slice.fine P.site m J ⊆ (mesh 𝒯 m a.1).cut := by
      simp only [mesh,Slice.extra,ite_eq_left h₁,Subset.refl]
    have h₄ := Slice.fine_survival hm hJ E.many hm' a.2 k
      ((le_max_right _ _).trans hk) (le_trans (Nat.succ_le_succ hk') h₃)
    rcases x with ⟨r,x⟩
    have he : r = J := hx.1.trans h₁
    subst r
    exact (h₄ x).trans (mul_le_mul_of_nonneg_left (alive_anti _ h₃) (by norm_num))
  · have h₄ : x.1 < lastOrder A R := hx.1.trans_lt (h₁.trans_eq E.last)
    have h₅ := Slice.behind_survival (𝒯 := 𝒯) a.1 x.2 hx.2 h₄ (Nat.succ_le_succ h₂)
      (show 0 < m by have := E.many; omega)
    rw [h₅]
    exact (Slice.alive_le _ _ _).trans (by norm_num)

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
