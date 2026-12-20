module

public import ONModel3D.StatisticalMechanics.Directional.Interaction

/-! The part of the finite energy seen by a single spin and its uniform
six-neighbor bound, ising-ii/random.md, lines 68–73 and 101–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open scoped InnerProductSpace

variable {N : ℕ+} {U : Finset Site} {i : Site}

theorem energy_exposure (hi : i ∈ U) (b : Boundary N) (σ : SpinConfiguration N) (s : Spin N) :
    energy U b (Function.update σ i s) = residual U b i σ + exposure U b i σ s := by
  have hsub := incident_mono (Finset.singleton_subset_iff.mpr hi)
  have he {x : Site} (hx : x ≠ i) (y : Site) :
      selected U b (Function.update σ i s) x y = selected U b σ x y := by
    simp only [selected, Function.update_of_ne hx]
  rw [energy, ← Finset.sum_sdiff hsub]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun e h => ?_
    have hn := (Finset.mem_sdiff.mp h).2
    simp only [mem_incident, Finset.mem_singleton, not_or] at hn
    rw [term, term, he hn.1, he hn.2]
  · refine Eq.trans ?_ (sum_incident i (fun j => ⟪s.val,(selected U b σ j i).val⟫_ℝ))
    refine Finset.sum_congr rfl fun e h => ?_
    have hm : mate i e ≠ i := ne_of_mem_of_not_mem (mate_mem h) (not_adjacent i)
    rw [term_symm U b _ h, he hm]
    simp only [selected, ite_eq_left hi, Function.update_self]

theorem abs_exposure (U : Finset Site) (b : Boundary N) (i : Site)
    (σ : SpinConfiguration N) (s : Spin N) : |exposure U b i σ s| ≤ 6 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ adjacent i, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [norm_eq_of_mem_sphere, one_mul] using
        abs_real_inner_le_norm s.val (selected U b σ j i).val
    _ ≤ 6 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_adjacent i

theorem continuous_exposure (U : Finset Site) (b : Boundary N) (i : Site) :
    Continuous (Function.uncurry (exposure U b i)) := by
  have hs : Continuous (fun p : SpinConfiguration N × Spin N => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hc (j : Site) : Continuous (fun p : SpinConfiguration N × Spin N =>
      (selected U b p.1 j i).val) :=
    continuous_subtypeVal.comp ((continuous_selected U j i).comp
      (continuous_const.prodMk continuous_fst))
  exact continuous_finsetSum (adjacent i) fun j _ => hs.inner (𝕜 := ℝ) (hc j)

theorem continuous_residual (U : Finset Site) (b : Boundary N) (i : Site) :
    Continuous (residual U b i) := by
  have hc (x y : Site) : Continuous (fun σ => (selected U b σ x y).val) :=
    continuous_subtypeVal.comp ((continuous_selected U x y).comp
      (continuous_const.prodMk continuous_id))
  exact continuous_finsetSum _ fun e _ => (hc e.1 (target e)).inner (𝕜 := ℝ) (hc (target e) e.1)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
