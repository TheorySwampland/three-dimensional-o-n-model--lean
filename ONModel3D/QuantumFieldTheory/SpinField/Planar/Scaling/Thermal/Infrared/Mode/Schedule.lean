module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Trial

/-! Retain each fixed reference test and its corresponding two-row minor
on a single diagonal. The retained list is finite on every mesh row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Filter
open scoped Topology

private theorem grid (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ a in atTop, good i a) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → ∀ j k m,
        (∀ᶠ i in atTop, ∀ᶠ a in atTop, P j k m i a) → ∀ᶠ i in atTop, P j k m i (v i) := by
  let good (i a : ℕ) := ∀ j ≤ i, ∀ k ≤ i, ∀ m ≤ i, (∀ᶠ n in atTop, P j k m i n) → P j k m i a
  refine ⟨good,fun i => ?_,fun v hv j k m h => ?_⟩
  · refine (eventually_all_finite (Set.finite_Iic i)).mpr fun j _ => ?_
    refine (eventually_all_finite (Set.finite_Iic i)).mpr fun k _ => ?_
    refine (eventually_all_finite (Set.finite_Iic i)).mpr fun m _ => ?_
    by_cases h : ∀ᶠ n in atTop, P j k m i n
    · exact h.mono fun _ ha _ => ha
    exact Eventually.of_forall fun _ ha => (h ha).elim
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop k,eventually_ge_atTop m,h]
    with i hj hk hm hi
  exact hv i j hj k hk m hm hi

def Scheduled (L : ℕ → Row) (G : ℝ → ℝ) (H A : Dipole) (r S : ℕ → ℝ)
    (e γ a N T : ℝ) : Prop :=
  ∀ j : ℕ, ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ i in atTop,
    Reference (L i) G H A e a N T (radius (j+k) (S i)) k ε ∧
    Minor (L i) G H A e γ B (r i) (radius (j+k) (S i)) k

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {r S : ℕ → ℝ} {e γ a N T : ℝ}

theorem schedule
    (hf : ∀ j : ℕ, ∀ ε > (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      Reference (L n) G H A e a N T (radius (j+k) (S i)) k ε)
    (hg : ∀ j : ℕ, ∃ B > (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      Minor (L n) G H A e γ B (r i) (radius (j+k) (S i)) k) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ n in atTop, good i n) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Scheduled (L ∘ v) G H A r S e γ a N T := by
  choose B hB hb using hg
  let δ (m : ℕ) := 1/((m:ℝ)+1)
  let P (j k m i n : ℕ) :=
    Reference (L n) G H A e a N T (radius (j+k) (S i)) k (δ m) ∧
    Minor (L n) G H A e γ (B j) (r i) (radius (j+k) (S i)) k
  obtain ⟨good,hd,hv⟩ := grid P
  refine ⟨good,hd,fun v h j => ⟨B j,hB j,fun ε hε => ?_⟩⟩
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m,hm⟩ := (ht.eventually_le_const hε).exists
  filter_upwards [hf j _ (by unfold δ; positivity : 0 < δ m),hb j] with k hf' hg'
  have hi := hv v h j k m ((hf'.and hg').mono fun _ hh => hh.1.and hh.2)
  filter_upwards [hi] with i hi'
  obtain ⟨⟨hu,hw,hx,hy⟩,hz⟩ := hi'
  exact ⟨⟨hu.trans hm,hw.trans hm,hx,hy⟩,hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
