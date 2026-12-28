module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Power

/-!
# Comparing the charged response against two exteriors

At each mesh the same stack is used twice. The determinant cancels its
coefficient before either limit, so no convergence of this auxiliary
coefficient or nonvanishing of a chosen target is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt tripleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open scoped Topology


variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c H : ℝ}
    {P N P' N' : List (Point 2)} {u v : Point 2} {d : ℕ}

/-- Folded single reading in the physical units of the exterior. -/
def one (G : Words) (Δ H : ℝ) (P N : List (Point 2)) : ℝ :=
  value G [0] [] P N / factor Δ H ^ N.length

/-- The three-point cluster with fixed exterior, before removing its scale. -/
def three (G : Words) (P N : List (Point 2)) (u v : Point 2) (s : ℝ) : ℝ :=
  value G [0, s • u] [s • v] P N

def normalized (G : Words) (Δ H : ℝ) (P N : List (Point 2)) (u v : Point 2) (s : ℝ) : ℝ :=
  three G P N u v s / factor Δ H ^ N.length / factor Δ (s * separation u v)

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
    (hH : 0 < H) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Tendsto (fun s => one (reading K c) Δ H P' N' * normalized (reading K c) Δ H P N u v s -
      one (reading K c) Δ H P N * normalized (reading K c) Δ H P' N' u v s) (𝓝[>] 0) (𝓝 0) := by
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

  obtain ⟨h, hh, hproject⟩ := Cluster.project (hc.regular.control hc.grid) d hH hR hρ
  obtain ⟨ζ, hζ, h₁⟩ := single_uniform hc hs H hh
  obtain ⟨ζ', hζ', h₂⟩ := single_uniform hc hs' H hh
  obtain ⟨b, J, hb, hJ⟩ := hproject (min ζ ζ') (lt_min hζ hζ')
  filter_upwards [eventual_nodup hs hu hv huv, eventual_nodup hs' hu hv huv,
    eventual_inner hb hv huv] with s hs₁ hs₂ hin
  obtain ⟨hs₀, hs₀', hi⟩ := hin
  rw [Real.dist_eq, sub_zero]
  have hlim := ((triple_limit hc hs₁ H (s * separation u v)).const_mul L').sub
    ((triple_limit hc hs₂ H (s * separation u v)).const_mul L)
  refine lt_of_le_of_lt (le_of_tendsto hlim.abs ?_) hsml
  filter_upwards [ht, ht', h₁, h₂, hJ le_rfl hs₀ hs₀', hi] with k hk hk' ha ha' hj hi'
  have hentry : Cluster.Entry ν z (homogeneous Δ) H R (min ζ ζ') h H d k
      (P.map (index k)) (N.map (index k)) L :=
    ⟨hk, hL, fun x hx => ha x (hx.trans (min_le_left _ _))⟩
  have hentry' : Cluster.Entry ν z (homogeneous Δ) H R (min ζ ζ') h H d k
      (P'.map (index k)) (N'.map (index k)) L' :=
    ⟨hk', hL', fun x hx => ha' x (hx.trans (min_le_right _ _))⟩
  exact determinant_le hL hL' (hj hentry hi') (hj hentry' hi')

theorem determinant (hc : Channel ν z K Δ c)
    (hs : (0 :: (P ++ N)).Nodup) (hs' : (0 :: (P' ++ N')).Nodup)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Tendsto (fun s : ℝ => s ^ (2 * Δ) *
      (value (reading K c) [0] [] P' N' * three (reading K c) P N u v s -
        value (reading K c) [0] [] P N * three (reading K c) P' N' u v s)) (𝓝[>] 0) (𝓝 0) := by
  let d := P.length + N.length + P'.length + N'.length + 3
  have h₁ := eventual_target hs (d := d) (by unfold d; omega)
  have h₂ := eventual_target hs' (d := d) (by unfold d; omega)
  obtain ⟨H, hH, ht, ht'⟩ := ((show ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H from self_mem_nhdsWithin).and
    (h₁.and h₂)).exists
  have hl := (determinant_normalized hc hs hs' ht ht' hH hu hv huv).const_mul
    (factor Δ H ^ N.length * factor Δ H ^ N'.length * factor Δ (separation u v))
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs₀
  change 0 < s at hs₀
  have hm := separation_pos u hv huv
  have he : factor Δ (s * separation u v) = (s ^ (2 * Δ))⁻¹ * factor Δ (separation u v) := by
    rw [factor, Real.mul_rpow hs₀.le hm.le, neg_mul, Real.rpow_neg hs₀.le, factor, neg_mul]
  have hn := (Ring.factor_pos Δ hH).ne'
  have hp := (Ring.factor_pos Δ hm).ne'
  simp only [one, normalized, he]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold
end
