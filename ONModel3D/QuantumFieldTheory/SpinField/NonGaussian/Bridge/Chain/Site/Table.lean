module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Passage

/-! Rewrite the comparison at a site in terms of scaled tables. An outer chain adds one single insertion to every table, and the operators at the site commute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P : Type} (A : Place P) {a ψ b : A.I → ℝ} {k m : Kernel A.I}

/-- One more single insertion. -/
def next (f : ℕ × ℕ → ℝ) (s : ℕ × ℕ) : ℝ := f (s.1+1,s.2)

theorem wave_table (h p u : ℝ) (k : Kernel A.I) :
    u * wave A.graph a ψ b h p k = tide h p (table A a ψ b u k) := (tide_mul ..).symm

theorem wave_congr (h p : ℝ) (hk : ∀ ⦃F : Reading A.I⦄, Measurable F → act k F = act m F) :
    wave A.graph a ψ b h p k = wave A.graph a ψ b h p m := by
  simp only [wave,hk (measurable_chains ..)]

theorem wave_next (h p u : ℝ) (hk : ∀ ⦃F : Reading A.I⦄, Measurable F →
      act k F = act m (act (mix A.graph a b) F)) :
    u * wave A.graph a ψ b h p k = tide h p (next (table A a ψ b u m)) := by
  rw [wave_table]
  refine congrArg (tide h p) (funext fun s => ?_)
  rw [next,table,table,hk (measurable_chains ..),mix_flip _ a b (measurable_chains ..),chains_left]

/-- The comparison at one site, scaled by the units of a single and of a double leg. -/
theorem compare_tables (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (h p : ℝ) (x : A.I) :
    let R (t : Shape) := table A a ψ b (A.scale x t) (t.kernel A.graph a ψ b x)
    let Y := table A a ψ b (A.double x) (ring A.graph x ψ)
    let T := tide h p
    let T' := fun f => tide h p (next f)
    0 ≤ (p*h*T' (R .leg)+2*p^2*T' (R .arm)-T (R .leg)) *
        (h^2*T (R .legs)+4*h*p*T (R .cross)+4*p^2*T (R .arms)-2*T Y) +
      (h*T (R .leg)+2*p*T (R .arm)) *
        (2*h*T (R .legs)+4*p*T (R .cross) -
          p*(h^2*T' (R .legs)+4*h*p*T' (R .cross)+4*p^2*T' (R .arms)-2*T' Y)) := by
  intro R Y T T'
  let g := A.graph
  let L := mix g (spot x) a
  let M := arm g (spot x) ψ b
  let K := ring g x ψ
  let W := wave g a ψ b h p
  have hm {F : Reading A.I} (k : Kernel A.I) (hF : Measurable F) : Measurable (act k F) :=
    measurable_act k hF
  have hu := A.single_nonneg x
  have hv := A.double_nonneg x
  have e₁ : A.single x * W L = T (R .leg) := wave_table ..
  have e₂ : A.single x * W M = T (R .arm) := wave_table ..
  have e₃ : A.double x * W (cat L L) = T (R .legs) := wave_table ..
  have e₄ : A.double x * W (cat L M) = T (R .cross) := wave_table ..
  have e₅ : W (cat M L) = W (cat L M) := wave_congr A h p fun F hF => by
    rw [act_cat _ _ hF,act_cat _ _ hF,act_comm _ _ hF]
  have e₆ : A.double x * W (cat M M) = T (R .arms) := wave_table ..
  have e₇ : A.double x * W K = T Y := wave_table ..
  have x₁ : W (mix g a (spot x)) = W L := wave_congr A h p fun F hF => mix_flip g _ _ hF
  have x₂ : W (cat (mix g a (spot x)) L) = W (cat L L) := wave_congr A h p fun F hF => by
    rw [act_cat _ _ hF,act_cat _ _ hF,mix_flip g a _ (hm L hF)]
  have x₃ : W (cat (mix g a (spot x)) M) = W (cat L M) := wave_congr A h p fun F hF => by
    rw [act_cat _ _ hF,act_cat _ _ hF,mix_flip g a _ (hm M hF)]
  have n₁ (k : Kernel A.I) ⦃F : Reading A.I⦄ (hF : Measurable F) :
      act (cat (mix g a b) k) F = act k (act (mix g a b) F) := by
    rw [act_cat _ _ hF,act_comm _ _ hF]
  have n₂ (k l : Kernel A.I) ⦃F : Reading A.I⦄ (hF : Measurable F) :
      act (cat (cat (mix g a b) k) l) F = act (cat k l) (act (mix g a b) F) := by
    rw [act_cat _ _ hF,n₁ k (hm l hF),act_cat _ _ (hm _ hF),act_comm _ l hF]
  have d₁ : A.single x * W (cat (mix g a b) L) = T' (R .leg) := wave_next A h p _ (n₁ L)
  have d₂ : A.single x * W (cat (mix g a b) M) = T' (R .arm) := wave_next A h p _ (n₁ M)
  have d₃ : A.double x * W (cat (cat (mix g a b) L) L) = T' (R .legs) := wave_next A h p _ (n₂ L L)
  have d₄ : A.double x * W (cat (cat (mix g a b) L) M) = T' (R .cross) := wave_next A h p _ (n₂ L M)
  have d₅ : A.double x * W (cat (cat (mix g a b) M) L) = T' (R .cross) :=
    wave_next A h p _ fun F hF => by
      rw [n₂ M L hF,act_cat _ _ (hm _ hF),act_comm M L (hm _ hF)]
      exact (act_cat _ _ (hm _ hF)).symm
  have d₆ : A.double x * W (cat (cat (mix g a b) M) M) = T' (R .arms) := wave_next A h p _ (n₂ M M)
  have d₇ : A.double x * W (cat (mix g a b) K) = T' Y := wave_next A h p _ (n₁ K)
  have hh := compare_waves g ha hψ hb ha h p x
  change 0 ≤ (p*h*W (cat (mix g a b) L)+2*p^2*W (cat (mix g a b) M)-W (mix g a (spot x))) *
      (h^2*W (cat L L)+2*h*p*(W (cat L M)+W (cat M L))+4*p^2*W (cat M M)-2*W K) +
    (h*W L+2*p*W M) * (2*h*W (cat (mix g a (spot x)) L)+4*p*W (cat (mix g a (spot x)) M) -
      p*(h^2*W (cat (cat (mix g a b) L) L)+2*h*p*(W (cat (cat (mix g a b) L) M)+
        W (cat (cat (mix g a b) M) L))+4*p^2*W (cat (cat (mix g a b) M) M)-
          2*W (cat (mix g a b) K))) at hh
  rw [e₅,x₁,x₂,x₃] at hh
  refine (mul_nonneg (mul_nonneg hu hv) hh).trans_eq ?_
  rw [← e₁,← e₂,← e₃,← e₄,← e₆,← e₇,← d₁,← d₂,← d₃,← d₆,← d₇]
  linear_combination (-(A.single x)*(h*W L+2*p*W M)*p*2*h*p) * (d₄+d₅)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
