module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Shell

/-! The normalized square trace of the massive Green function is at most
`109 / ρ` once the side exceeds the length `1 / ρ`. This includes the zero mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open Filter PhaseDiagram StatMech.FrontierA

variable {ρ : ℝ} {k : ℕ}

private theorem compare_mode {d L u : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hu : 0 ≤ u)
    (hd : 16 / L ^ 2 * u ≤ d) :
    1 / (ρ ^ 2 + d) ^ 2 ≤ L ^ 4 * (1 / ((ρ * L) ^ 2 + u) ^ 2) := by
  have he : u / L ^ 2 ≤ d := le_trans (by rw [div_mul_eq_mul_div]; gcongr; linarith) hd
  calc
    _ ≤ 1 / (ρ ^ 2 + u / L ^ 2) ^ 2 := by gcongr
    _ = _ := by
      rw [show ρ ^ 2 + u / L ^ 2 = ((ρ * L) ^ 2 + u) / L ^ 2 by field_simp, div_pow]
      rw [one_div_div, ← pow_mul]
      ring

private theorem nonzero_bound (hρ : 0 < ρ) (k : ℕ) :
    ∑ p ∈ (Finset.univ : Finset (DyadicTorus k)).erase 0,
      1 / (ρ ^ 2 + isingTorusCharacterDispersion (isingTorusMomentumChar p)) ^ 2 ≤
        108 * (isingDyadicSide k : ℝ) ^ 3 / ρ := by
  classical
  let L : ℝ := isingDyadicSide k
  let M := isingDyadicSide k / 2
  let S := (Finset.univ : Finset (DyadicTorus k)).erase 0
  let f : DyadicTorus k → StatMech.Lattice.Site 3 := isingTorusCenteredIntMomentum
  let w (m : StatMech.Lattice.Site 3) := 1 / ((ρ * L) ^ 2 + integerMomentumNormSq m) ^ 2
  have hL : 0 < L := by unfold L; exact_mod_cast isingDyadicSide_pos k
  have hs (p : DyadicTorus k) (hp : p ∈ S) : p ∈ isingTorusLowMomentum 3 k M :=
    (isingTorusLowMomentum_mem_iff p).mpr
      ⟨(Finset.mem_erase.mp hp).1, fun i => ZMod.natAbs_valMinAbs_le (p i)⟩
  have him : S.image f ⊆ integerMomentumBoxWithoutZero 3 M := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact isingTorusLowMomentum_centeredInt_mem_box (hs p hp)
  calc
    _ ≤ ∑ p ∈ S, L ^ 4 * w (f p) :=
      Finset.sum_le_sum fun p hp => compare_mode hρ hL (integerMomentumNormSq_nonneg _)
        (isingTorusCharacterDispersion_centered_lower (hs p hp) le_rfl)
    _ = L ^ 4 * ∑ m ∈ S.image f, w m := by
      rw [← Finset.mul_sum, Finset.sum_image isingTorusCenteredIntMomentum_injective.injOn]
    _ ≤ L ^ 4 * (108 / (ρ * L)) :=
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg him
        (f := w) (fun _ _ _ => by unfold w; positivity)).trans (sum_shell_le (mul_pos hρ hL) M))
        (by positivity)
    _ = 108 * L ^ 3 / ρ := by field_simp

theorem dispersion_bound (hρ : 0 < ρ) : ∀ᶠ k in atTop,
    ∑ χ : Periodic.Frequency k, 1 / (ρ ^ 2 + isingTorusCharacterDispersion χ) ^ 2 ≤
      109 * Fintype.card (DyadicTorus k) / ρ := by
  filter_upwards [Periodic.tendsto_inv_side.eventually (gt_mem_nhds hρ)] with k hk
  have hL : 0 < (isingDyadicSide k : ℝ) := by exact_mod_cast isingDyadicSide_pos k
  have hV : (Fintype.card (DyadicTorus k) : ℝ) = (isingDyadicSide k : ℝ) ^ 3 := by
    exact_mod_cast isingDyadicTorus_card 3 k
  have hz : 1 / (ρ ^ 2 + isingTorusCharacterDispersion
      (isingTorusMomentumChar (0 : DyadicTorus k))) ^ 2 ≤ (isingDyadicSide k : ℝ) ^ 3 / ρ := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hL.le)
      (le_of_lt (show (isingDyadicSide k : ℝ)⁻¹ < ρ from hk)) 3
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)] at h
    rw [(isingTorusMomentumChar_eq_zero_iff _).mpr rfl,
      show isingTorusCharacterDispersion (0 : Periodic.Frequency k) = 0 by
        simp [isingTorusCharacterDispersion], add_zero]
    field_simp
    exact h
  rw [← Equiv.sum_comp isingTorusMomentumEquiv, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0), hV]
  exact (add_le_add (nonzero_bound hρ k) hz).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
