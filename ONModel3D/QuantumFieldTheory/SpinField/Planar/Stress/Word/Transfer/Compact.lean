module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Range

/-! Uniform bounds for moving lattice centers in compact sets of distinct configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical Filter QFTInfra.Foundation
open scoped Topology

variable {m : ℕ} {a : ℕ → Spacing}

def ProductBound (a : ℕ → Spacing) (F : ℕ → (Fin m → Site) → ℝ) : Prop :=
  ∀ C ρ : ℝ, 0 ≤ C → 0 < ρ →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∀ y : Fin m → Site,
      Enclosed C ρ (position (a k) ∘ y) → |F k y| ≤ M

theorem productBound_of_limit {F : ℕ → (Fin m → Site) → ℝ} {f : Config 2 m → ℝ}
    (h : ∀ {u : ℕ → ℕ}, Tendsto u atTop atTop →
      ∀ (x : ℕ → Fin m → Site) (y : Config 2 m), Function.Injective y →
        Tendsto (fun k => position (a (u k)) ∘ x k) atTop (𝓝 y) →
        Tendsto (fun k => F (u k) (x k)) atTop (𝓝 (f y))) :
    ProductBound a F := by
  intro C ρ hC hρ
  by_contra hn
  have hbad (j : ℕ) : ∃ k ≥ j, ∃ y : Fin m → Site, Enclosed C ρ (position (a k) ∘ y) ∧
      (j : ℝ) < |F k y| := by
    by_contra hgood
    push Not at hgood
    exact hn ⟨j, Nat.cast_nonneg _, eventually_atTop.mpr ⟨j, hgood⟩⟩
  choose u hu x he hx using hbad
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  obtain ⟨y, hy, ψ, hψ, hm⟩ := (compact_enclosed (ι := Fin m) hC ρ).tendsto_subseq
    (x := fun j => position (a (u j)) ∘ x j) he
  have ht' := ht.comp hψ.tendsto_atTop
  have hlim := (h ht' (x ∘ ψ) y (Enclosed.inj hy hρ) hm).abs
  have hu' : Tendsto (fun j => (ψ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  obtain ⟨j, hj, hj'⟩ := ((hlim.eventually_le_const (lt_add_one _)).and
    (hu'.eventually (eventually_ge_atTop (|f y| + 1)))).exists
  exact (hx (ψ j)).not_ge (hj.trans hj')

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
