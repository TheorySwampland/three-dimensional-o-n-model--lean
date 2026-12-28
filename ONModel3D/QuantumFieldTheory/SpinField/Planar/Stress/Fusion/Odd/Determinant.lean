module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.List

/-!
# Determinant cancellation for continuum charge packets

Each positive contraction factor is held fixed during the lattice
limit. The inner packet has a common response for both exterior
words, so its unknown coefficient cancels in a determinant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open Fold (Words aggregate value anchor one)
open scoped Topology

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {A B P N P' N' : List (Point 2)} {b H D : ℝ} {d : ℕ}
open Scaling.Collision.Replica.Gate (pack)

def many (G : Words) (P N A B : List (Point 2)) (s : ℝ) : ℝ :=
  value G (shrink s A) (shrink s B) P N

def normalized (G : Words) (Δ H D : ℝ) (P N A B : List (Point 2)) (s : ℝ) : ℝ :=
  many G P N A B s / factor Δ H ^ N.length / factor Δ (s * D) ^ B.length / cost B.length

theorem packet_empty (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (z : UnitFn) (k : ℕ) (Γ : Gauge) (R : ℝ) (P N : List Site) (u : ℝ) (A B : List Site) :
    packet Stack.empty ν z k Γ R P N u A B =
      blend (Cloud.site ν z k) A B [] [] P N / normalAt Γ R N.length /
        Γ.rate u ^ B.length / cost B.length := by
  have ht (A : List Site) : tags true (pack A) = A := by
    simpa only [List.nil_append,show tags true ([] : Replica.Free.Legs) = [] from rfl]
      using Replica.Gate.tags_true_pack [] A
  have hf (A : List Site) : tags false (pack A) = [] :=
    Replica.Gate.tags_false_pack [] A
  simp only [packet,Scaling.Collision.Odd.foldedAt, Scaling.Collision.Odd.avg,
    Stack.read_empty hν,Terminal.tags_append,blend,ht,hf]

theorem packet_limit (h : Channel ν z K Δ c) {s : ℝ}
    (hs : ((shrink s A ++ P) ++ (shrink s B ++ N)).Nodup) (R D : ℝ) :
    Tendsto (fun k => packet Stack.empty ν z k (homogeneous Δ) R
      (P.map (index k)) (N.map (index k)) (s * D) (sites k s A) (sites k s B)) atTop
      (𝓝 (normalized (reading K c) Δ R D P N A B s)) := by
  refine (((Fold.limit h hs representative_limit).div_const (factor Δ R ^ N.length)
    |>.div_const (factor Δ (s * D) ^ B.length)).div_const (cost B.length)).congr fun k => ?_
  rw [packet_empty h.regular.free, List.length_map, sites_length]
  rfl

private theorem determinant_le {A A' L L' J R ε : ℝ}
    (hL : |L| ≤ R) (hL' : |L'| ≤ R)
    (h : |A - L * J| ≤ ε) (h' : |A' - L' * J| ≤ ε) :
    |L' * A - L * A'| ≤ 2 * R * ε := by
  rw [show L' * A - L * A' = L' * (A - L * J) - L * (A' - L' * J) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  have hR := (abs_nonneg _).trans hL
  exact add_le_add (mul_le_mul hL' h (abs_nonneg _) hR)
    (mul_le_mul hL h' (abs_nonneg _) hR)

theorem determinant_normalized (hc : Channel ν z K Δ c)
    (hs : (0 :: (P ++ N)).Nodup) (hs' : (0 :: (P' ++ N')).Nodup)
    (ht : ∀ᶠ k in atTop, Target k H H d (P.map (index k)) (N.map (index k)))
    (ht' : ∀ᶠ k in atTop, Target k H H d (P'.map (index k)) (N'.map (index k)))
    (hH : 0 < H) (ha : (A ++ B).Nodup) (hlen : A.length = B.length + 1)
    (hD : 0 < D) (hsep : ∀ x ∈ A, ∀ y ∈ B, D < dist x y)
    (hd : A.length + B.length + P.length + N.length + P'.length + N'.length + 3 ≤ d) :
    Tendsto (fun s => one (reading K c) Δ H P' N' * normalized (reading K c) Δ H D P N A B s -
      one (reading K c) Δ H P N * normalized (reading K c) Δ H D P' N' A B s) (𝓝[>] 0) (𝓝 0) := by
  let L := one (reading K c) Δ H P N
  let L' := one (reading K c) Δ H P' N'
  let R := 1 + |L| + |L'|
  have hR : 0 < R := by unfold R; positivity
  have hL : |L| ≤ R := by unfold R; linarith [abs_nonneg L']
  have hL' : |L'| ≤ R := by unfold R; linarith [abs_nonneg L]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let ρ := ε / 2 / (2 * R)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsml : 2 * R * ρ < ε := by
    unfold ρ
    rw [mul_div_cancel₀ _ (by positivity : 2 * R ≠ 0)]
    exact half_lt_self hε

  obtain ⟨h, hh, hproject⟩ := project_packet (hc.regular.control hc.grid) d hH hR hρ
  obtain ⟨ζ, hζ, h₁⟩ := Fold.single_uniform hc hs H hh
  obtain ⟨ζ', hζ', h₂⟩ := Fold.single_uniform hc hs' H hh
  obtain ⟨b, J, hb, hJ⟩ := hproject (min ζ ζ') (lt_min hζ hζ')
  filter_upwards [distinct ha hs, distinct ha hs',
    eventual_close hb hD hsep] with s hs₁ hs₂ hin
  obtain ⟨hs₀, hs₀', hi⟩ := hin
  rw [Real.dist_eq, sub_zero]
  have hlim := ((packet_limit hc hs₁ H D).const_mul L').sub
    ((packet_limit hc hs₂ H D).const_mul L)
  refine lt_of_le_of_lt (le_of_tendsto hlim.abs ?_) hsml
  filter_upwards [ht, ht', h₁, h₂, hJ le_rfl hs₀ hs₀', hi] with k hk hk' ha ha' hj hi'
  have hentry : Cluster.Entry ν z (homogeneous Δ) H R (min ζ ζ') h H d k
      (P.map (index k)) (N.map (index k)) L :=
    ⟨hk, hL, fun x hx => ha x (hx.trans (min_le_left _ _))⟩
  have hentry' : Cluster.Entry ν z (homogeneous Δ) H R (min ζ ζ') h H d k
      (P'.map (index k)) (N'.map (index k)) L' :=
    ⟨hk', hL', fun x hx => ha' x (hx.trans (min_le_right _ _))⟩
  have hl : (sites k s A).length = (sites k s B).length + 1 := by
    simpa only [sites_length] using hlen
  exact determinant_le hL hL'
    (hj hentry hi' hl (by rw [sites_length,List.length_map]; omega)
      (by rw [sites_length,List.length_map]; omega))
    (hj hentry' hi' hl (by rw [sites_length,List.length_map]; omega)
      (by rw [sites_length,List.length_map]; omega))

theorem determinant (hc : Channel ν z K Δ c)
    (hs : (0 :: (P ++ N)).Nodup) (hs' : (0 :: (P' ++ N')).Nodup)
    (ha : (A ++ B).Nodup) (hlen : A.length = B.length + 1) :
    Tendsto (fun s : ℝ => (s ^ (2 * Δ)) ^ B.length *
      (value (reading K c) [0] [] P' N' * many (reading K c) P N A B s -
        value (reading K c) [0] [] P N * many (reading K c) P' N' A B s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D,hD,hsep⟩ := separation ha
  let d := A.length + B.length + P.length + N.length + P'.length + N'.length + 3
  have h₁ := Fold.eventual_target hs (d := d) (by unfold d; omega)
  have h₂ := Fold.eventual_target hs' (d := d) (by unfold d; omega)
  obtain ⟨H, hH, ht, ht'⟩ := ((show ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H from self_mem_nhdsWithin).and
    (h₁.and h₂)).exists
  have hl := (determinant_normalized hc hs hs' ht ht' hH ha hlen hD hsep le_rfl).const_mul
    (factor Δ H ^ N.length * factor Δ H ^ N'.length * factor Δ D ^ B.length * cost B.length)
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs₀
  change 0 < s at hs₀
  have he : factor Δ (s * D) = (s ^ (2 * Δ))⁻¹ * factor Δ D := by
    rw [factor, Real.mul_rpow hs₀.le hD.le, neg_mul, Real.rpow_neg hs₀.le, factor, neg_mul]
  have hn := (Ring.factor_pos Δ hH).ne'
  have hp := (Ring.factor_pos Δ hD).ne'
  have hc₀ := (cost_pos B.length).ne'
  simp only [Fold.one, normalized, he, mul_pow, inv_pow]
  field_simp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
