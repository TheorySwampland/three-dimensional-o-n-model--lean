module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry.Cross

/-! Assign every selected cluster to the crossing parts of the endpoint partition, deficit-mirror.md L11. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset


theorem geometry (K : ℕ) (b : ℝ) :
    ∃ N₀ : ℕ, ∀ {B f n g W R k : ℕ} {A : Layout B f} {ε s : ℝ}
      {r : Fin n → Fin B} {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark},
      N₀ * W ≤ R → Rough.Scales g W R s → A.Good g W R k K ε b → 2 < #D →
      z ∈ sample (Resample.pinned A K W r ξ) D → (∏ a ∈ D, A.coeff r a (z a)) ≠ 0 →
      ∀ π : Finpartition (Box.ends D), Linked Prod.fst D π.parts →
      ∃ d : Finset (Endpoint f n) → ℕ,
        #(sets A (R/W) D ξ) ≤ ∑ P ∈ π.parts, d P ∧
        ∀ P ∈ π.parts, Marks (fun i : ↥P => place A.p (A.w ∘ r) z i)
          (W * top (R/W)) (W * step (R/W)) (d P) := by
  obtain ⟨N₀,h₀⟩ := Geometry.threshold K b
  refine ⟨N₀,?_⟩
  intro B f n g W R k A ε s r D ξ z hR hs h hD hz hn π hπ
  have hv := h₀ ((R:ℝ)/W)
    ((le_div_iff₀ (by exact_mod_cast hs.w_one : (0:ℝ) < W)).mpr (by exact_mod_cast hR))
  exact (Geometry.placed hv hs.w_one h hz hn).assign hv hD hπ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
