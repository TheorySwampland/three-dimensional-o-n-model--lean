module

public import ONModel3D.StatisticalMechanics.Prism.Bonds

/-! Read a fixed pair of finite transverse windows on a larger pair
of prism levels, ising-ii/prism/bridge.md, lines 21–38. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter

variable {N : ℕ+} {S B : Finset Site}

def pairTest (h : S ⊆ B) (F G : C(Pattern N S, ℝ)) :
    C(Pattern N B × Pattern N B, ℝ) :=
  let R : Pattern N B → Pattern N S := Finset.restrict₂ (π := fun _ => Spin N) h
  have hR : Continuous R := Finset.continuous_restrict₂ h
  ⟨fun z => F (R z.1) * G (R z.2),
    (F.continuous.comp (hR.comp continuous_fst)).mul
      (G.continuous.comp (hR.comp continuous_snd))⟩

theorem pairTest_bound (h : S ⊆ B) (F G : C(Pattern N S, ℝ)) (z : Pattern N B × Pattern N B) :
    |pairTest h F G z| ≤ ‖F‖ * ‖G‖ := by
  rw [← Real.norm_eq_abs]
  let R : Pattern N B → Pattern N S := Finset.restrict₂ (π := fun _ => Spin N) h
  change ‖F (R z.1) * G (R z.2)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (F.norm_coe_le_norm _) (G.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

theorem pairTest_apply (h : S ⊆ B) (F G : C(Pattern N S, ℝ)) (k : Fin 3) (t s : ℤ)
    (σ : SpinConfiguration N) :
    pairTest h F G (rowAt k B t σ, rowAt k B s σ) =
      F (rowAt k S t σ) * G (rowAt k S s σ) := rfl

private theorem dependsOn_rows (A : Finset Site) (H : Pattern N A × Pattern N A → ℝ)
    (k : Fin 3) (t s : ℤ) :
    DependsOn (fun σ => H (rowAt k A t σ, rowAt k A s σ))
      (↑(level k A t ∪ level k A s) : Set Site) := by
  intro σ τ he
  apply congrArg H
  apply Prod.ext
  · funext x
    apply he (x.val + (Pi.single k t : Site))
    exact Finset.mem_union.mpr (.inl (mem_level.mpr (by simp)))
  · funext x
    apply he (x.val + (Pi.single k s : Site))
    exact Finset.mem_union.mpr (.inr (mem_level.mpr (by simp)))

theorem dependsOn_pairTest (h : S ⊆ B) (F G : C(Pattern N S, ℝ)) (k : Fin 3) (t s : ℤ) :
    DependsOn (fun σ => pairTest h F G (rowAt k B t σ, rowAt k B s σ))
      (↑(level k B t ∪ level k B s) : Set Site) :=
  dependsOn_rows B (pairTest h F G) k t s

theorem dependsOn_pairTest_small (h : S ⊆ B) (F G : C(Pattern N S, ℝ)) (k : Fin 3) (t s : ℤ) :
    DependsOn (fun σ => pairTest h F G (rowAt k B t σ, rowAt k B s σ))
      (↑(level k S t ∪ level k S s) : Set Site) :=
  dependsOn_rows S (fun z => F z.1 * G z.2) k t s

theorem eventually_subset_face {k : Fin 3} (hS : ∀ x ∈ S, x k = 0) :
    ∀ᶠ n in atTop, S ⊆ LayerChain.face k (n + 1) := by
  filter_upwards [eventually_subset_box S] with n hn x hx
  exact Finset.mem_filter.mpr ⟨PhaseDiagram.Pressure.box_succ n (hn hx), hS x hx⟩

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
end
