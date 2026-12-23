module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Table

/-! The composite leg inequality at the selected sites. The limits of the scaled readings of a leg, an arm and their pairings satisfy the quadratic inequality that makes an arm with vanishing mass nonpositive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {U : Ultrafilter ι} {A : ι → Place P} {C : P → ℝ} {D : ℝ} {n : ℕ} {c : ℝ}
  {a ψ b : ∀ i, (A i).I → ℝ} {x : ∀ i, (A i).I}

/-- Sites at which all deficits vanish behind every shape and ring, and all values are bounded. -/
structure Quiet (A : ι → Place P) (U : Ultrafilter ι) (x : ∀ i, (A i).I) : Prop where
  shape : ∀ t n α m, Tendsto (fun i => (A i).view n t ((A i).dip n α m) (x i)) U (𝓝 0)
  ring : ∀ n α m, Tendsto (fun i => (A i).orbit n ((A i).dip n α m) (x i)) U (𝓝 0)
  shape_bound : ∀ t n, ∃ B : ℝ, ∀ᶠ i in U, (A i).view n t (fun _ => 1) (x i) ≤ ENNReal.ofReal B
  ring_bound : ∀ n, ∃ B : ℝ, ∀ᶠ i in U, (A i).orbit n (fun _ => 1) (x i) ≤ ENNReal.ofReal B

theorem Regular.quiet (h : Regular A C D U) :
    ∃ x : ∀ i, (A i).I, (∀ i, 0 < (A i).weight (x i)) ∧ Quiet A U x := by
  obtain ⟨x,h₀,h₁,h₂,h₃,h₄⟩ := h.sites
  exact ⟨x,h₀,h₁,h₂,h₃,h₄⟩

theorem tame_shape {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
    {a ψ b : I → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : I) (t : Shape) :
    Tame g (t.kernel g a ψ b x) := by
  have hL := tame_mix g (spot_nonneg x) ha
  have hA (y : I) := tame_arm g (ψ := ψ) (spot_nonneg y) hb
  cases t
  · exact hL
  · exact hA x
  · exact hL.cat hL
  · exact hL.cat (hA x)
  · exact (hA x).cat (hA x)
  · refine hL.cat ?_
    choose e he hE using fun y => (tame_mix g (spot_nonneg x) (spot_nonneg y)).cat (hA y)
    exact ⟨_,ENNReal.sum_ne_top.mpr fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (he y),
      capped_blend hE⟩

theorem tame_ring {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
    (x : I) (ψ : I → ℝ) : Tame g (ring g x ψ) := capped_ring g x

namespace Within

theorem tight_within (h : Within A n c a ψ b) (t : Shape) (i : ι) (y : (A i).I) :
    Tight (ENNReal.ofReal c) 4 (t.kernel (A i).graph (a i) (ψ i) (b i) y) ((A i).frame n t y) :=
  have hc := zero_le_one.trans h.one
  Shape.tight _ (ENNReal.one_le_ofReal.mpr h.one) (window_le hc (h.a_le i))
    (window_le hc (h.ψ_le i)) (window_le hc (h.b_le i)) y t

theorem ring_within (h : Within A n c a ψ b) (i : ι) (y : (A i).I) :
    Tight (ENNReal.ofReal c) 1 (ring (A i).graph y (ψ i)) (ring (A i).graph y ((A i).marks n)) :=
  tight_ring _ y (window_le (zero_le_one.trans h.one) (h.ψ_le i))

/-- Transfer an estimate in the base windows to all windows below them. -/
theorem transfer {j : ℕ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {k m : ∀ i, Kernel (A i).I}
    (hk : ∀ i, Tight (ENNReal.ofReal c) j (k i) (m i)) (h : Within A n c a ψ b) (α β : ℕ)
    (ht : Tendsto (fun i => ENNReal.ofReal (u i) * (act (m i) (fun r => Z (A i).graph r *
      (A i).dip n α β r) 1 / Z (A i).graph 1)) U (𝓝 0)) :
    Tendsto (fun i => u i * nu (A i).graph (act (k i) (gap (A i).graph (a i) (ψ i) (b i) α β)))
      U (𝓝 0) := by
  have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c^j * ENNReal.ofReal c^(2*α+3*β))
    ht (.inr (by finiteness))
  rw [mul_zero] at hz
  have hs := real_limit (tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun i => ENNReal.ofReal (u i) * (act (k i) (gap (A i).graph (a i) (ψ i) (b i) α β) 1 /
      Z (A i).graph 1)) tendsto_const_nhds hz (fun _ => zero_le) fun i => ?_)
  · refine hs.congr fun i => ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hu i)]
    rfl
  have hm := measurable_gap (A i).graph (A i).w ((A i).marks n) (A i).w α β
  have h₁ := hk i (measurable_gap (A i).graph (a i) (ψ i) (b i) α β) (hm.const_mul _) zero_le_one
    fun r _ _ => h.gap_le α β i r
  rw [act_scale _ hm] at h₁
  refine (mul_le_mul_right (ENNReal.div_le_div_right h₁ _) _).trans_eq ?_
  rw [← mul_assoc (ENNReal.ofReal c^j),mul_div_assoc,mul_left_comm]
  rfl

/-- Values below the base windows are bounded at a quiet site. -/
theorem worth_bound {j : ℕ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {k m : ∀ i, Kernel (A i).I}
    (hk : ∀ i, Tight (ENNReal.ofReal c) j (k i) (m i)) {B : ℝ}
    (hb : ∀ᶠ i in U, ENNReal.ofReal (u i) * (act (m i) (fun r => Z (A i).graph r * 1) 1 /
      Z (A i).graph 1) ≤ ENNReal.ofReal B) :
    ∃ B' : ℝ, ∀ᶠ i in U, 0 ≤ worth (A i) (u i) (k i) ∧ worth (A i) (u i) (k i) ≤ B' := by
  refine ⟨(ENNReal.ofReal c^j * ENNReal.ofReal B).toReal,hb.mono fun i hi =>
    ⟨mul_nonneg (hu i) nu_nonneg,?_⟩⟩
  have h₁ := hk i (measurable_Z (A i).graph) ((measurable_Z (A i).graph).mul_const 1) zero_le_one
    fun r _ _ => (mul_one _).ge
  have h₂ : ENNReal.ofReal (u i) * (act (k i) (Z (A i).graph) 1 / Z (A i).graph 1) ≤
      ENNReal.ofReal c^j * ENNReal.ofReal B := by
    refine (mul_le_mul_right (ENNReal.div_le_div_right h₁ _) _).trans ?_
    rw [mul_div_assoc,mul_left_comm]
    exact mul_le_mul_right hi _
  have h₃ := ENNReal.toReal_mono (by finiteness) h₂
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hu i)] at h₃

/-- The composite leg inequality for one leg window a, one mark window ψ and one end window b. -/
theorem composite (h : Within A n c a ψ b) (hA : Regular A C D U) (hx : Quiet A U x)
    {κ : Shape → ℝ} (hκ : ∀ t ≠ Shape.far, Tendsto (fun i => worth (A i) ((A i).scale (x i) t)
      (t.kernel (A i).graph (a i) (ψ i) (b i) (x i))) U (𝓝 (κ t))) :
    κ .leg^2*κ .arms - 2*κ .leg*κ .arm*κ .cross + κ .legs*κ .arm^2 ≤ 0 := by
  have hscale (t : Shape) (i : ι) := (A i).scale_nonneg (x i) t
  have hn (t : Shape) (ht : t ≠ .far) : 0 ≤ κ t :=
    ge_of_tendsto (hκ t ht) (.of_forall fun i => mul_nonneg (hscale t i) nu_nonneg)
  obtain ⟨X,Y,hX,hY,hcap⟩ := h.chains_cap hA
  have hlim (α m : ℕ) : ∃ v, Tendsto (fun i => nu (A i).graph
      (chains (A i).graph (a i) (ψ i) (b i) α m)) U (𝓝 v) := by
    refine Separation.bounded_limit U (C := X^α*Y^m) (hcap.mono fun i hi => ⟨nu_nonneg,?_⟩)
    exact ((hi α m).nu_le ENNReal.ofReal_ne_top).trans_eq (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨v,hv⟩ := hlim 1 0
  obtain ⟨μ,hμ⟩ := hlim 0 1
  obtain ⟨B,hB⟩ := hx.ring_bound n
  obtain ⟨B',hB'⟩ := worth_bound (fun i => (A i).double_nonneg (x i))
    (fun i => h.ring_within i (x i)) hB
  obtain ⟨y,hy⟩ := Separation.bounded_limit U hB'
  refine semidefinite (Y := y) (hn .leg (by decide)) (hn .arm (by decide)) fun p q => ?_
  have hs (t : Shape) (ht : t ≠ .far) := h.tide_limit hA hv hμ (hscale t)
    (fun i => tame_shape (A i).graph (h.a_nonneg i) (h.b_nonneg i) (x i) t)
    (fun α m => transfer (hscale t) (fun i => h.tight_within t i (x i)) h α m (hx.shape t n α m))
    (hκ t ht) p q
  have hr := h.tide_limit hA hv hμ (fun i => (A i).double_nonneg (x i))
    (fun i => tame_ring (A i).graph (x i) (ψ i))
    (fun α m => transfer (fun i => (A i).double_nonneg (x i)) (fun i => h.ring_within i (x i))
      h α m (hx.ring n α m)) hy p q
  have hh := fun i => compare_tables (A i) (h.a_nonneg i) (h.ψ_nonneg i) (h.b_nonneg i) p q (x i)
  have ht := ge_of_tendsto (((((hs .leg (by decide)).2.const_mul (q*p)).add
    ((hs .arm (by decide)).2.const_mul (2*q^2))).sub (hs .leg (by decide)).1).mul
      ((((hs .legs (by decide)).1.const_mul (p^2)).add ((hs .cross (by decide)).1.const_mul (4*p*q))).add
        ((hs .arms (by decide)).1.const_mul (4*q^2)) |>.sub (hr.1.const_mul 2)) |>.add
    ((((hs .leg (by decide)).1.const_mul p).add ((hs .arm (by decide)).1.const_mul (2*q))).mul
      ((((hs .legs (by decide)).1.const_mul (2*p)).add ((hs .cross (by decide)).1.const_mul (4*q))).sub
        (((((hs .legs (by decide)).2.const_mul (p^2)).add ((hs .cross (by decide)).2.const_mul (4*p*q))).add
          ((hs .arms (by decide)).2.const_mul (4*q^2)) |>.sub (hr.2.const_mul 2)).const_mul q))))
    (.of_forall hh)
  have hE := calm_pos p q v μ
  have hq : 0 ≤ (calm p q v μ)^2 * ((p*κ .leg+2*q*κ .arm)*(2*p*κ .legs+4*q*κ .cross) -
      κ .leg*(p^2*κ .legs+4*p*q*κ .cross+4*q^2*κ .arms-2*y)) := ht.trans_eq (by ring)
  have := nonneg_of_mul_nonneg_right hq (by positivity)
  linarith only [this]

end Within

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
