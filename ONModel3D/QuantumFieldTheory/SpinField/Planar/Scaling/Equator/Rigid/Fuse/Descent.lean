module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Singular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Circle

/-! Descend an inversion identity by two slots without transforming
a moving pole. Only the new dipole collapses, and its two endpoints
are fixed pointwise by inversion throughout the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation Reflect
open FirstZero.Ball (Analytic Away)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {n m : ℕ} {K : Kernel 2} {Δ : ℝ}

/-- Inversion at one fixed order, in signed channels. -/
def Inverts (K : Kernel 2) (Δ : ℝ) (n : ℕ) : Prop :=
  ∀ (s : Fin n → Bool) (x : Config 2 n), Function.Injective x → Away x →
    channel K s (positions x) = FirstZero.Ball.weight Δ x * channel K s x

theorem Inverts.down (h : Inverts K Δ (n+2)) (hf : Bounded K) (hk : Analytic K)
    (hs : Singular K) : Inverts K Δ n := by
  intro s x hi hx
  obtain ⟨a, ha, hax, ht⟩ := circle x
  have hv : Tendsto id (𝓝[≠] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ b in 𝓝[≠] a, a ≠ b :=
    by filter_upwards [self_mem_nhdsWithin] with _ hb; exact Ne.symm hb
  have hm : ∀ᶠ b in 𝓝[≠] a, ∀ i, b ≠ x i :=
    eventually_all.mpr fun i => hv.eventually (eventually_ne_nhds (hax i))
  refine tendsto_nhds_unique_of_frequently_eq
    (hf.ratio hk s (injective hi) (apart ha hax) hv hn (hs a))
    ((hf.ratio hk s hi hax hv hn (hs a)).const_mul (FirstZero.Ball.weight Δ x)) ?_
  refine (ht.and_eventually (hn.and hm)).mono ?_
  rintro b ⟨hb, hne, hb'⟩
  have he := h (extend s) _ (distinct hi hne hax hb') (away_prepend ha hb hx)
  rw [inversion_prepend ha hb, weight_prepend ha hb] at he
  simp only [id_eq, he, mul_div_assoc]

theorem Inverts.even (h : Inverts K Δ (m+m)) (hf : Bounded K) (hk : Analytic K)
    (hs : Singular K) (hn : n ≤ m) : Inverts K Δ (n+n) := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [show m.succ+m.succ = m+m+2 by omega] at h
    exact ih (h.down hf hk hs)

theorem inverts_of_sparse (hf : Bounded K) (hk : Analytic K) (hs : Singular K)
    (h : ∃ᶠ m in atTop, Inverts K Δ (m+m)) (hn : Even n) : Inverts K Δ n := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨_, hm, hkm⟩ := (h.and_eventually (eventually_ge_atTop k)).exists
  exact hm.even hf hk hs hkm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse
end
