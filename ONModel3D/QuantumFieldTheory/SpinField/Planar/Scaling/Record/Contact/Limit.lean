module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Suppression

/-! The small parameters are selected in the order forced by
the two excursions. Every occupation or coupling inequality is a
statement on finite free graphs, before the outer limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Axis Filter
open IntegerCharge.Growth.History (State)

/-- Marked mass of late returns. For each fixed outward radius,
neighborhoods shrink only after taking the outer-scale limit. -/
@[expose] def Late (ν : State) (V : Annulus) (u : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, ∀ c H ε : ℝ, 0 < c → 0 < H → 0 < ε →
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      returns ν V N (u n) (c * 2^(u n-l)) (H * 2^(u n-p)) ≤ ε * clock ν (u n)

/-- A sufficiently small inner radius gives a small reverse cost.
The intermediate radius is fixed before the target accuracy. -/
@[expose] def Saving (ν : State) (V : Annulus) (u : ℕ → ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ p : ℕ,
    ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      Reverse ν V N (u n) ((2:ℝ)^(u n-k)/4) ((2:ℝ)^(u n-p)) ε

variable {ν : State} {V : Annulus} {B : ℕ} {u : ℕ → ℕ} {K M U d ε : ℝ}

theorem small_mass (hν : IsFreeBoundaryState betaChi ν)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 < K) (hU : 0 < U)
    (hr : Retain ν V B K) (ho : ∀ j ≥ V.L, ∀ᶠ N in atTop, Occupation ν V U N j)
    (hu : Tendsto u atTop atTop) (hf : Flat ν u M) (ht : Late ν V u)
    (hq : Saving ν V u) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ l ≥ k+2, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      apartMass ν V (u n) k l N ≤ constant V U K * ε * M := by
  filter_upwards [hq] with k hk
  obtain ⟨p,hp⟩ := hk ε he
  obtain ⟨l,hl,ha⟩ := ((eventually_ge_atTop (max (k+2) (p+3))).and
    (ht p 6 (1/2) ε (by norm_num) (by norm_num) he)).exists
  obtain ⟨r,hrr,hb⟩ := ((eventually_ge_atTop (max (l+4) V.L)).and
    (ht l (B+10) 1 ε (by positivity) one_pos he)).exists
  obtain ⟨hkl,hpl⟩ := max_le_iff.mp hl
  obtain ⟨hlr,hrv⟩ := max_le_iff.mp hrr
  refine ⟨l,hkl,?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop r),hf r,hp,ha,hb] with n hn hflat hp' ha' hb'
  have hij : u n-r + V.L ≤ u n := by omega
  filter_upwards [ho (u n) (by omega),hr _ _ hij,hp',ha',hb'] with N ho' hr' hq' ha'' hb''
  have ha₁ : returns ν V N (u n) (6 * (2:ℝ)^(u n-l)) ((2:ℝ)^(u n-p)/2) ≤
      ε * clock ν (u n) := by simpa only [one_div,inv_mul_eq_div] using ha''
  have hb₁ : returns ν V N (u n) (((B:ℝ)+10) * 2^(u n-r)) ((2:ℝ)^(u n-l)) ≤
      ε * clock ν (u n) := by simpa only [one_mul] using hb''
  have h := suppression_dyadic hν hm hK.le hU.le he.le hkl hpl hlr hrv hn ho' hr' ha₁ hb₁ hq'
  apply le_of_mul_le_mul_right _ (weight_pos hν (u n-r))
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hflat (mul_pos (constant_pos V hU.le hK) he).le)

theorem exclude_flat (hν : IsFreeBoundaryState betaChi ν)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 < K) (hU : 0 < U) (hd : 0 < d)
    (hr : Retain ν V B K) (ho : ∀ j ≥ V.L, ∀ᶠ N in atTop, Occupation ν V U N j)
    (hc : InteriorMass ν V d) (hu : Tendsto u atTop atTop)
    (hM : 0 < M) (hf : Flat ν u M) (ht : Late ν V u) (hq : Saving ν V u) : False := by
  have hp := constant_pos V hU.le hK
  obtain ⟨ε,he,he'⟩ := exists_between (show 0 < d/2 / (constant V U K * M) by positivity)
  have hs : constant V U K * ε * M < d/2 := by
    rw [mul_right_comm]
    exact (lt_div_iff₀' (by positivity)).mp he'
  obtain ⟨m,hb⟩ := eventually_atTop.mp (small_mass hν hm hK hU hr ho hu hf ht hq he)
  obtain ⟨k,hk,w,hw,hw'⟩ := separate hν hd hc (single hν hm hK.le hU.le hr ho) hu hf m
  obtain ⟨l,hl,h⟩ := hb k hk
  obtain ⟨n,hn,hn'⟩ := ((hw' l hl).and (hw.tendsto_atTop.eventually h)).exists
  obtain ⟨N,hN,hN'⟩ := (hn.and_eventually hn').exists
  exact hs.not_ge (hN.trans hN')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
