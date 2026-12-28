module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Projection

/-!
# Uniform projection onto one charge

A packet of arbitrary length competes with a single positive charge
on the same sequence of shells. Its coefficient depends only on the
interior variables. The comparison works simultaneously for exterior
words fitting the shared length budget.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price pack mean
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology
open Cluster (Entry)

abbrev ResponseTable := ℕ → ℝ → List Site → List Site → ℝ

structure Approximation (ν : State) (z : UnitFn) (Γ : Gauge) (H T M R ζ h : ℝ)
    (d k : ℕ) (S : Stack) (δ : ℝ) (J : ResponseTable) : Prop where
  pos : 0 < δ
  one : ∀ {B : ℝ}, H ≤ B → ∀ᶠ n in Γ.net, ∀ {P N L},
    Entry ν z Γ H R ζ h B d n P N L →
      ∀ p, ‖point n p‖ ≤ δ →
      |singleAt S ν z n Γ B P N p - L * (1 - h) ^ k| ≤ error (remainder d T M + R) h k
  many : ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ δ → ∀ᶠ n in Γ.net, ∀ {P N L},
    Entry ν z Γ H R ζ h B d n P N L →
      ∀ {p q : List Site}, Close n δ u p q → p.length = q.length + 1 →
      p.length + 1 + P.length ≤ d → q.length + 1 + N.length ≤ d →
      |packet S ν z n Γ B P N u p q -
        (packet Stack.empty ν z n Γ B P N u p q - L * J n u p q)| ≤
      error (remainder d T M + R) h k

variable {ν : State} {z : UnitFn} {Γ : Gauge} {C M T η H ε R ζ h δ r : ℝ}
    {S : Stack} {d k : ℕ} {J : ResponseTable} {e : Point 2}

theorem Approximation.empty (hζ : 0 < ζ) (hh : 0 ≤ h) :
    Approximation ν z Γ H T M R ζ h d 0 Stack.empty ζ (fun _ _ _ _ => 0) where
  pos := hζ
  one := by
    intro B _
    filter_upwards with n P N L ht p hp
    simpa only [pow_zero, mul_one, error] using ht.2.2 p hp
  many := by
    intro B u _ _ _
    filter_upwards with n P N L ht p q _ _ _ _
    simpa only [mul_zero, sub_zero, sub_self, abs_zero, error] using hh

private theorem mean_close {n : ℕ} {D : Zone} {F : Site → ℝ} {L E : ℝ}
    (hb : ∀ w ∈ D.sites n, |F w - L| ≤ E) : |mean D n F - L| ≤ E := by
  have hi := Ring.abs_avg_le_of_forall (n := n) (x := D.center) (r := D.width)
    (F := fun w => F w - L) hb
  rwa [Ring.avg_sub, Ring.avg_const] at hi

private theorem mean_product {n : ℕ} {D : Zone} {F G : Site → ℝ} {L E : ℝ}
    (hf : ∀ w ∈ D.sites n, |F w| ≤ 2097152)
    (hg : ∀ w ∈ D.sites n, |G w - L| ≤ E) :
    |mean D n (fun w => F w * G w) - mean D n F * L| ≤ 2097152 * E := by
  unfold mean
  rw [← Ring.avg_mul, ← Ring.avg_sub]
  refine Ring.abs_avg_le_of_forall fun w hw => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (hf w hw) (hg w hw) (abs_nonneg _) (by norm_num)

/-- Push the joint estimate through the next inner ring. -/
theorem Approximation.push (ha : Approximation ν z Γ H T M R ζ h d k S δ J)
    (hp : PushAt ν z Γ C M T η H ε S r h e) (hr : 2 * r ≤ δ) (hR : 0 ≤ R) :
    ∃ θ J', Approximation ν z Γ H T M R ζ h d (k + 1)
      (S.push r (Γ.shell 0 e r) (-h)) θ J' := by
  have hK := remainder_nonneg d hp.old.nonneg M
  have h₀ := hp.new.centered.pos
  obtain ⟨ρ, hρ, hlink⟩ := link_close_at hp.old.control h₀ hp.pos
  let D := Γ.shell 0 e r
  let J' : ResponseTable := fun n u p q => J n u p q +
    h * mean D n (factorAt ν z n Γ u p q) * (1 - h) ^ k
  let θ := min ρ (r / 16)
  have hθ : θ ≤ r / 16 := min_le_right _ _
  have hθr : θ ≤ r := by linarith only [hθ, h₀]
  have hθδ : θ ≤ δ := by linarith only [hθ, h₀, hr]
  refine ⟨θ, J', lt_min hρ (by positivity), ?_, ?_⟩
  · intro B hB
    filter_upwards [ha.one hB, hp.advance_single d hB, hp.between, hlink] with
      n hs hstep hw hl P N L ht p hq
    have hi : Inside n r p := by unfold Inside; linarith only [hq, hθ, h₀]
    refine single_step hp.pos.le hp.small hR hK (hstep ht.1 hi)
      (hs ht p (hq.trans hθδ)) (mean_close fun w hmem => ?_)
    have h' := hw w hmem
    exact single_product hp.pos.le hp.small ht.2.1
      (hl p w (hq.trans (min_le_left _ _)) h') (hs ht w (h'.upper.trans hr))
  · intro B u hB hu hδ
    filter_upwards [ha.one hB, ha.many hB hu (hδ.trans hθδ), advance hp d hB hu,
      hp.between, factor_bound hp.old.control h₀ hp.comparable hu]
      with n hs ht hstep hw hf P N L hsrc p q hi hc h₁ h₂
    have hi' := hi.mono hθr
    refine triple_step hp.pos.le hp.small hR hK (hstep hsrc.1 hi' hc h₁ h₂) (ht hsrc (hi.mono hθδ) hc h₁ h₂)
      (mean_product (D := D) (F := factorAt ν z n Γ u p q) ?_ ?_)
    · exact fun w hmem => hf hi' (hw w hmem) hc
    exact fun w hmem => hs hsrc w ((hw w hmem).upper.trans hr)

theorem Approximation.finish (ha : Approximation ν z Γ H T M R ζ h d k S δ J)
    (hs : ReadyAt ν z Γ C M T η H ε S) (hh : 0 < h) (hu : h ≤ 1) (hR : 0 ≤ R) :
    ∃ b : ℝ, 0 < b ∧ ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ b →
      ∀ᶠ n in Γ.net, ∀ {P N L}, Entry ν z Γ H R ζ h B d n P N L →
        ∀ {p q : List Site}, Close n b u p q → p.length = q.length + 1 →
      p.length + 1 + P.length ≤ d → q.length + 1 + N.length ≤ d →
          |packet Stack.empty ν z n Γ B P N u p q - L * J n u p q| ≤
          finalError (remainder d T M + R) R (price d T) h k := by
  obtain ⟨ρ, hρ, hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (radius_small_at Γ hs.control.small hs.centered.pos hh)
  let b := min ρ (min δ ε)
  have hb : 0 < b := lt_min hρ (lt_min ha.pos hs.centered.pos)
  have hbδ : b ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hbε : b ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b, hb, fun {B u} hB hp hδ => ?_⟩
  obtain ⟨_, _, hc⟩ := hr (show u ∈ Set.Ioc 0 ρ from ⟨hp, hδ.trans (min_le_left _ _)⟩)
  filter_upwards [ha.one hB, ha.many hB hp (hδ.trans hbδ), terminal hs d hB hp hbε]
    with n h1 h3 h₂ P N L ht p q hv hlen h₁ h₂'
  have hbound (i : Site) (hi : Inside n b i) :
      |singleAt S ν z n Γ B P N i| ≤ error (remainder d T M + R) h k + R * (1 - h) ^ k := by
    have hm := pow_nonneg (sub_nonneg.mpr hu) k
    have hi' : ‖point n i‖ ≤ δ := by unfold Inside at hi; linarith only [hi, hb, hbδ]
    have ht' := (abs_sub_abs_le_abs_sub _ _).trans (h1 ht i hi')
    rw [abs_mul, abs_of_nonneg hm] at ht'
    linarith only [ht', mul_le_mul_of_nonneg_right ht.2.1 hm]
  have hK := add_nonneg (remainder_nonneg d hs.nonneg M) hR
  have hpow := mul_nonneg hR (pow_nonneg (sub_nonneg.mpr hu) k)
  have herr := error_nonneg hK hh.le k
  have hprice := zero_le_one.trans (price_one d hs.nonneg)
  have hF := (h₂ ht.1 hv hlen (by omega) (by omega) _
    (add_nonneg herr hpow) hbound).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hprice))
  change |packet S ν z n Γ B P N u p q| ≤ _ at hF
  have hD := h3 ht (hv.mono hbδ) hlen h₁ h₂'
  have hdiff := abs_sub_abs_le_abs_sub
    (packet Stack.empty ν z n Γ B P N u p q - L * J n u p q)
    (packet S ν z n Γ B P N u p q)
  rw [abs_sub_comm] at hD
  unfold finalError
  linarith only [hF, hdiff, hD, hpow, herr, mul_nonneg hprice hh.le]

/-- The shell radii and signs follow `Collision.Odd.iterate_at`. The
joint estimates here use the enlarged inner box at each stage. -/
private theorem iterate (hr : Ring.Control ν z Γ)
    (hc : Ring.CapacityAt ν z Γ 256 M) (d : ℕ) (hT : 0 ≤ T) (hη : 0 < η)
    (ht : η*T*Real.exp (8*T) ≤ 1/4) (hH : 0 < H) (hR : 0 ≤ R) (hζ : 0 < ζ)
    (hh : 0 < h) (hu : h ≤ 1) (hm : M*h ≤ 1/8) (k : ℕ) (hk : (k:ℝ)*(M*h) ≤ T) :
    ∃ (S : Stack) (ε δ : ℝ) (J : ResponseTable),
      ReadyAt ν z Γ 256 M T η H ε S ∧ S.total M = (k:ℝ)*(M*h) ∧
      Approximation ν z Γ H T M R ζ h d k S δ J := by
  induction k with
  | zero =>
    exact ⟨Stack.empty,H/16,ζ,_,ReadyAt.empty hr hc hT hη.le ht hH,
      by simp [Stack.empty_total], Approximation.empty hζ hh.le⟩
  | succ k ih =>
    have hb : M*h + (k:ℝ)*(M*h) ≤ T := by
      simpa only [Nat.cast_succ,add_mul,one_mul,add_comm (M*h)] using hk
    obtain ⟨S,ε,δ,J,hs,he,ha⟩ := ih (le_trans
      (le_add_of_nonneg_left (mul_pos hc.1 hh).le) hb)
    obtain ⟨u,hu',hδ,hc',hε,ho,hratio⟩ :=
      record_radius hr hs.centered.pos (lt_min hη hh) (half_pos ha.pos)
    have ho' : Γ.rate ε ≤ η * Γ.rate u :=
      ho.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Γ.pos hu').le)
    have he' : ‖(1 : Point 2)‖ = 1 := norm_one
    have hcost : M * |-h| + S.total M ≤ T := by rw [abs_neg,abs_of_pos hh,he]; exact hb
    have hnew := hs.push le_rfl he' hu' hε ho'
      (by rw [abs_neg,abs_of_pos hh]; exact hm) hcost hc'
    have hp : PushAt ν z Γ 256 M T η H ε S u h 1 :=
      ⟨hs,hnew,he',hh,hu,hε,hratio.trans (min_le_right ..),hc'⟩
    obtain ⟨θ,J',ha'⟩ := ha.push hp (by linarith only [hδ]) hR
    exact ⟨_,_,θ,J',hnew,by rw [Stack.push_total,abs_neg,abs_of_pos hh,he,Nat.cast_succ]; ring,ha'⟩

/-- The coefficient is shared by all admissible exteriors. -/
theorem project_packet (hr : Ring.Control ν z Γ)
    (d : ℕ) (hH : 0 < H) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ ζ : ℝ, 0 < ζ → ∃ (ρ : ℝ) (J : ResponseTable), 0 < ρ ∧
      ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ ρ →
      ∀ᶠ n : ℕ in Γ.net, ∀ {P N L}, Entry ν z Γ H R ζ h B d n P N L →
      ∀ {p q : List Site}, Close n ρ u p q → p.length = q.length + 1 →
      p.length + 1 + P.length ≤ d → q.length + 1 + N.length ≤ d →
        |packet Stack.empty ν z n Γ B P N u p q - L * J n u p q| ≤ ε := by
  obtain ⟨M,hc⟩ := Ring.exists_capacity_at hr 256 (by norm_num)
  obtain ⟨T,h,k,hT,hh,hu,hm,hk,hsmall⟩ := exists_steps d hc.1 hR hε
  obtain ⟨η,hη,ht⟩ := leak_exists T hT.le
  refine ⟨h,hh,fun ζ hζ => ?_⟩
  obtain ⟨S,σ,δ,J,hs,_,ha⟩ := iterate hr hc d hT.le hη ht hH hR.le hζ hh hu hm k hk
  obtain ⟨ρ,hρ,hf⟩ := ha.finish hs hh hu hR.le
  refine ⟨ρ,J,hρ,fun {B u} hB h₀ hd => ?_⟩
  filter_upwards [hf hB h₀ hd] with n hn P N L hsrc p q hv hlen h₁ h₂
  exact (hn hsrc hv hlen h₁ h₂).trans hsmall



end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
