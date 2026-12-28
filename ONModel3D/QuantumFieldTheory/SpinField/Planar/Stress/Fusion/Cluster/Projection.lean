module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Choice

/-!
# Projection of arbitrary separated inner triples

The negative annular iteration of the collision estimate applies
without requiring the positive charges to be the closest pair. Both
the central box and the separation scale may be taken arbitrarily
small after the choice of shells.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology


variable {ν : State} {z : UnitFn} {Γ : Gauge} {C M T η H ε R ζ h δ : ℝ}
    {S : Stack} {d k : ℕ} {J : Coefficient}

theorem Comparison.finish (ha : Comparison ν z Γ H T M R ζ h d k S δ J)
    (hs : ReadyAt ν z Γ C M T η H ε S) (hh : 0 < h) (hu : h ≤ 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ b →
      ∀ᶠ n in Γ.net, ∀ {P N L}, Entry ν z Γ H R ζ h B d n P N L →
        ∀ {p q v}, Inner n b u p q v →
          |tripleAt Stack.empty ν z n Γ B P N u p q v - L * J n u p q v| ≤
          finalError (remainder d T M + R) R (price d T) h k := by
  obtain ⟨ρ, hρ, hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (radius_small_at Γ hs.control.small hs.centered.pos hh)
  let b := min ρ (min δ ε)
  have hb : 0 < b := lt_min hρ (lt_min ha.pos hs.centered.pos)
  have hbδ : b ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hbε : b ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b, hb, fun {B u} hB hp hδ => ?_⟩
  obtain ⟨_, _, hc⟩ := hr (show u ∈ Set.Ioc 0 ρ from ⟨hp, hδ.trans (min_le_left _ _)⟩)
  filter_upwards [ha.one hB, ha.three hB hp (hδ.trans hbδ), terminal hs d hB hp]
    with n h1 h3 h₂ P N L ht p q v hv
  have hbound (i : Site) (hi : Inside n b i) :
      |singleAt S ν z n Γ B P N i| ≤ error (remainder d T M + R) h k + R * (1 - h) ^ k := by
    have hm := pow_nonneg (sub_nonneg.mpr hu) k
    have hi' : ‖point n i‖ ≤ δ := by unfold Inside at hi; linarith only [hi, hb, hbδ]
    have ht' := (abs_sub_abs_le_abs_sub _ _).trans (h1 ht i hi')
    rw [abs_mul, abs_of_nonneg hm] at ht'
    linarith only [ht', mul_le_mul_of_nonneg_right ht.2.1 hm]
  have hF := (h₂ ht.1 (hv.mono hbε)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (hbound p hv.first) (hbound q hv.second))
      (by norm_num))
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num)
      (zero_le_one.trans (price_one d hs.nonneg)))))
  have hD := h3 ht (hv.mono hbδ)
  have hdiff := abs_sub_abs_le_abs_sub
    (tripleAt Stack.empty ν z n Γ B P N u p q v - L * J n u p q v)
    (tripleAt S ν z n Γ B P N u p q v)
  rw [abs_sub_comm] at hD
  unfold finalError
  linarith only [hF, hdiff, hD]

/-- The shell radii and signs follow `Collision.Odd.iterate_at`. The
joint estimates here use the enlarged inner box at each stage. -/
private theorem iterate (hr : Ring.Control ν z Γ)
    (hc : Ring.CapacityAt ν z Γ 256 M) (d : ℕ) (hT : 0 ≤ T) (hη : 0 < η)
    (ht : η*T*Real.exp (8*T) ≤ 1/4) (hH : 0 < H) (hR : 0 ≤ R) (hζ : 0 < ζ)
    (hh : 0 < h) (hu : h ≤ 1) (hm : M*h ≤ 1/8) (k : ℕ) (hk : (k:ℝ)*(M*h) ≤ T) :
    ∃ (S : Stack) (ε δ : ℝ) (J : Coefficient),
      ReadyAt ν z Γ 256 M T η H ε S ∧ S.total M = (k:ℝ)*(M*h) ∧
      Comparison ν z Γ H T M R ζ h d k S δ J := by
  induction k with
  | zero =>
    exact ⟨Stack.empty,H/16,ζ,_,ReadyAt.empty hr hc hT hη.le ht hH,
      by simp [Stack.empty_total], Comparison.empty hζ hh.le⟩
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
theorem project (hr : Ring.Control ν z Γ)
    (d : ℕ) (hH : 0 < H) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ ζ : ℝ, 0 < ζ → ∃ (ρ : ℝ) (J : Coefficient), 0 < ρ ∧
      ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ ρ →
      ∀ᶠ n : ℕ in Γ.net, ∀ {P N L}, Entry ν z Γ H R ζ h B d n P N L →
      ∀ {p q v}, Inner n ρ u p q v →
        |tripleAt Stack.empty ν z n Γ B P N u p q v - L * J n u p q v| ≤ ε := by
  obtain ⟨M,hc⟩ := Ring.exists_capacity_at hr 256 (by norm_num)
  obtain ⟨T,h,k,hT,hh,hu,hm,hk,hsmall⟩ := exists_steps d hc.1 hR hε
  obtain ⟨η,hη,ht⟩ := leak_exists T hT.le
  refine ⟨h,hh,fun ζ hζ => ?_⟩
  obtain ⟨S,σ,δ,J,hs,_,ha⟩ := iterate hr hc d hT.le hη ht hH hR.le hζ hh hu hm k hk
  obtain ⟨ρ,hρ,hf⟩ := ha.finish hs hh hu
  refine ⟨ρ,J,hρ,fun {B u} hB h₀ hd => ?_⟩
  filter_upwards [hf hB h₀ hd] with n hn P N L hsrc p q v hv
  exact (hn hsrc hv).trans hsmall


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster
end
