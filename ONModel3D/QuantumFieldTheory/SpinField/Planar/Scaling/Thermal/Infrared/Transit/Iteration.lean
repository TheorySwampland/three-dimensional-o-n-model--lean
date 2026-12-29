module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Terminal

/-! Pass one freely chosen charged packet through a stack of
active layers. The comparison coefficient is shared by all tested
exteriors and may still depend on the mesh and the inner positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Collision Filter NonGaussian QFTInfra.Foundation
open Collision.Odd hiding ReadyAt PushAt
open Collision.Ring (Stack Gauge Zone)
open NonGaussian.Harmonic.Spatial (point)
open Length.Return (Path Control)
open Length.Return.Odd (ReadyAt PushAt CapacityAt)
open Stress.Fusion.Odd (Close ResponseTable packet factorAt)
open Stress.Fusion.Cluster (Entry)
open scoped Topology

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {C M T η H ε R ζ h δ r : ℝ}
    {S : Stack} {d k : ℕ} {J : ResponseTable} {e : Point 2}

theorem Approximation.finish (ha : Approximation ν z Γ H T M R ζ h d k S δ J)
    (hs : ReadyAt ν z Γ C M T η H ε S) (hh : 0 < h) (hu : h ≤ 1) (hR : 0 ≤ R) :
    ∃ b : ℝ, 0 < b ∧ ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ b →
      ∀ᶠ n in Γ.net, ∀ {P N L}, Entry (ν n) z Γ H R ζ h B d n P N L →
        ∀ {p q : List Site}, Close n b u p q → p.length = q.length + 1 →
      p.length + 1 + P.length ≤ d → q.length + 1 + N.length ≤ d →
          |packet Stack.empty (ν n) z n Γ B P N u p q - L * J n u p q| ≤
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
      |singleAt S (ν n) z n Γ B P N i| ≤ error (remainder d T M + R) h k + R * (1 - h) ^ k := by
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
  change |packet S (ν n) z n Γ B P N u p q| ≤ _ at hF
  have hD := h3 ht (hv.mono hbδ) hlen h₁ h₂'
  have hdiff := abs_sub_abs_le_abs_sub
    (packet Stack.empty (ν n) z n Γ B P N u p q - L * J n u p q)
    (packet S (ν n) z n Γ B P N u p q)
  rw [abs_sub_comm] at hD
  unfold finalError
  linarith only [hF, hdiff, hD, hpow, herr, mul_nonneg hprice hh.le]

/-- One stack and one charge coefficient suffice for the entire family
of outer words on this path. -/
private theorem iterate (hr : Control ν z Γ)
    (hc : CapacityAt ν z Γ 256 M) (d : ℕ) (hT : 0 ≤ T) (hη : 0 < η)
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
      Length.Return.Odd.record_radius hr hs.centered.pos (lt_min hη hh) (half_pos ha.pos)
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
theorem project_packet (hr : Control ν z Γ)
    (d : ℕ) (hH : 0 < H) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ ζ : ℝ, 0 < ζ → ∃ (ρ : ℝ) (J : ResponseTable), 0 < ρ ∧
      ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ ρ →
      ∀ᶠ n : ℕ in Γ.net, ∀ {P N L}, Entry (ν n) z Γ H R ζ h B d n P N L →
      ∀ {p q : List Site}, Close n ρ u p q → p.length = q.length + 1 →
      p.length + 1 + P.length ≤ d → q.length + 1 + N.length ≤ d →
        |packet Stack.empty (ν n) z n Γ B P N u p q - L * J n u p q| ≤ ε := by
  obtain ⟨M,hc⟩ := Length.Return.Odd.exists_capacity_at hr 256 (by norm_num)
  obtain ⟨T,h,k,hT,hh,hu,hm,hk,hsmall⟩ := exists_steps d hc.1 hR hε
  obtain ⟨η,hη,ht⟩ := leak_exists T hT.le
  refine ⟨h,hh,fun ζ hζ => ?_⟩
  obtain ⟨S,σ,δ,J,hs,_,ha⟩ := iterate hr hc d hT.le hη ht hH hR.le hζ hh hu hm k hk
  obtain ⟨ρ,hρ,hf⟩ := ha.finish hs hh hu hR.le
  refine ⟨ρ,J,hρ,fun {B u} hB h₀ hd => ?_⟩
  filter_upwards [hf hB h₀ hd] with n hn P N L hsrc p q hv hlen h₁ h₂
  exact (hn hsrc hv hlen h₁ h₂).trans hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
