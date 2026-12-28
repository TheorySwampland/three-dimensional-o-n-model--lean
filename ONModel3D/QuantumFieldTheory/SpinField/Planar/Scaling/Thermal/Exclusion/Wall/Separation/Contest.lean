module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cross

/-! Isolate the two families of crossed pairings. An unequal
vacuum pairing needs only a one-point estimate. All other crossings
are against the selected nonzero charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter Critical Uniqueness
open scoped Topology

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {χ : Γ}
  {P : ι → Γ → Pair} {A : ι → Finset Site}
  {H J W : ι → Set Site} {L : ι → Spin → Γ}

def Mixed (l : Filter ι) (P : ι → Γ → Pair) (k g : Γ) : Prop :=
  Tendsto (fun i => ∫ σ, (P i k).X σ * (P i g).Y σ ∂vacuum) l (𝓝 0)

/-- No estimates between two different competitors are needed. -/
structure Contest (l : Filter ι) (P : ι → Γ → Pair) (χ : Γ) (A : ι → Finset Site) : Prop where
  unit : ∀ i, (P i 0).X = 1 ∧ (P i 0).Y = 1
  support : ∀ k, ∀ᶠ i in l, DependsOn (P i k).X (A i : Set Site) ∧
    DependsOn (P i k).Y (A i : Set Site)ᶜ
  mean : ∀ k, k ≠ 0 →
    Tendsto (fun i => ∫ σ, (P i k).X σ ∂vacuum) l (𝓝 0) ∧
    Tendsto (fun i => ∫ σ, (P i k).Y σ ∂vacuum) l (𝓝 0)
  mixed : ∀ k, k ≠ 0 → k ≠ χ → Mixed l P k χ ∧ Mixed l P χ k

namespace Contest

theorem zero (h : Contest l P χ A) (k : Γ) (hk : k ≠ 0) :
    Mixed l P k 0 ∧ Mixed l P 0 k := by
  have hx (i) := (h.unit i).1
  have hy (i) := (h.unit i).2
  simpa only [Mixed,hx,hy,ContinuousMap.one_apply,mul_one,one_mul] using h.mean k hk

theorem target (h : Contest l P χ A) (k : Γ) (hk : k ≠ χ) :
    Mixed l P k χ ∧ Mixed l P χ k := by
  by_cases he : k = 0
  · subst k
    exact (h.zero χ (Ne.symm hk)).symm
  exact h.mixed k he hk

theorem compete (h : Contest l P χ A)
    (ht : TightChange l H J L)
    (hr : ∀ᶠ i in l, (rim (A i) : Set Site) ⊆ W i)
    (hb : ∀ k, Dominates l W (fun i => (fieldMeasure (P i k)).toMeasure)
      (fun i => Chamber.branch (H i) (J i) (L i) k)) :
    Match l W H J L (fun _ => vacuum) 0 ∧
    Match l W H J L (fun i => (fieldMeasure (P i χ)).toMeasure) χ := by
  have he : (fun i => (fieldMeasure (P i 0)).toMeasure) = (fun _ : ι => vacuum) :=
    funext fun i => Chamber.origin (h.unit i).1 (h.unit i).2
  constructor
  · rw [← he]
    exact ht.cross h.support hr (fun k hk => (h.zero k hk).1) (fun k hk => (h.zero k hk).2)
      (fun k _ => hb k)
  exact ht.cross h.support hr (fun k hk => (h.target k hk).1) (fun k hk => (h.target k hk).2)
    (fun k _ => hb k)

end Contest
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
