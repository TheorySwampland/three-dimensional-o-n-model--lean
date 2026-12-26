module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Factor

/-! The cutoff large enough to suppress the omitted Gaussian contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open Filter
open scoped Topology
open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable {β v : ℝ}

structure Scale (β : ℝ) (m : ℕ) (v : ℝ) : Prop where
  pos : 0 < v
  small : v ≤ 1
  large : 4 ≤ Real.log (2 / v)
  bound : 8 * β ≤ Real.log (2 / v)
  tail : 12 * Real.exp (2 * m) * (m : ℝ) *
    Real.exp (-(Outside.decay β) * Real.log (2 / v) ^ 2) ≤ v ^ 3

theorem eventually_scale (hβ : 0 < β) (m : ℕ) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), Scale β m v := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds zero_lt_one), Outside.eventually_large 4,
      Outside.eventually_large (8 * β),
      Outside.eventually_le hβ (12 * Real.exp (2 * m) * (m : ℝ))]
    with v hv h₁ h₂ h₃ h₄
  exact ⟨hv, h₁, h₂, h₃, h₄⟩

theorem Scale.shift_pos (h : Scale β m v) (N : ℕ+) (k : ℕ) :
    0 < shift N β k m v :=
  mul_pos (mul_pos h.pos (overhead_pos _ _ _ _ h.large)) (by positivity)

theorem Scale.error (h : Scale β m v) (hy : Y.card ≤ m) :
    12 * Real.exp (2 * m) * Y.card * Real.exp (-(Outside.decay β) * Real.log (2 / v) ^ 2)
      ≤ v ^ 3 :=
  le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) (by positivity))
    (Real.exp_pos _).le) h.tail

variable [Fintype V] [Fintype E] [Fintype J] [DecidableEq V] [DecidableEq E]

theorem Patch.site (P : Patch G ξ k m) (hs : 0 < s) (hs' : s ≤ 1) (hv : Scale G.β m v)
    (j : J) :
    (∫ x, inserted G s ξ (fun _ => v) (ξ j) x ∂G.snap s) ≤
      overhead N G.β k m (Real.log (2 / v)) *
        (∫ x, Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 (P.root j)) *
          tilt G s ξ (fun _ => v) x ∂G.snap s) +
      v ^ 3 * ∫ x, tilt G s ξ (fun _ => v) x ∂G.snap s := by
  have h₀ (j : J) : 0 ≤ (fun _ : J => v) j := hv.pos.le
  have h := (P.lift j).bound hs hs' hv.large ξ h₀ hv.bound (Real.exp_pos _).le
    (P.stable s _ hv.pos.le hv.small)
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (expense_le G k hv.large (P.sites_card j) (P.edges_card j))
      (anchor_nonneg G ξ _ hs h₀ _ k))
    (mul_le_mul_of_nonneg_right (hv.error (P.edges_card j))
      (zero_le_one.trans (one_le_tilt G ξ _ hs h₀))))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
