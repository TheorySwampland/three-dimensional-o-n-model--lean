module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry

/-! Compare two exteriors using one stack and the same sampled inner
coefficient. In particular the neighbourhood for the projection may
be chosen uniformly in the remote radius of the second exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Collision.Ring (factor factor_pos)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {b : ℕ → ℝ} {d : ℕ} {H R ε : ℝ} {y : Point 2}

private theorem cancel_common {a c J L B R δ : ℝ} (hB : 0 < B) (hL : |L| ≤ R)
    (ha : |a-L*J| ≤ δ) (hc : |c-B*J| ≤ δ) :
    |a - L / B * c| ≤ (1 + R/B) * δ := by
  have he : a - L / B * c = (a-L*J) - L/B*(c-B*J) := by field_simp; ring
  rw [he,add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add ha ?_)
  rw [abs_mul,abs_div,abs_of_pos hB]
  exact mul_le_mul (div_le_div_of_nonneg_right hL hB.le) hc (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans hL) hB.le)

private theorem change_scale {a c G F L B : ℝ} (hF : 0 < F)
    (hG : F/16 ≤ G) (hε : 0 < ε)
    (ha : |a/F - L/B * (c/F)| ≤ ε/16) :
    |a/G - L/B * (c/G)| ≤ ε := by
  have hg : 0 < G := lt_of_lt_of_le (by positivity) hG
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hF,div_le_iff₀ hF] at ha
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hg,div_le_iff₀ hg]
  exact ha.trans ((by ring : ε/16*F = ε*(F/16)).trans_le
    (mul_le_mul_of_nonneg_left hG hε.le))

theorem Unit.compare (hy : Unit Δ y) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ)
    (hc : CollisionLaw μ Δ b) (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d)
    (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ ζ : ℝ, 0 < ζ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {B L : ℝ} {X Y : List (Point 2)}, Admits H B d X Y →
      Source ν z Δ H R ζ t B d X Y L →
      ∀ {v : Point 2}, 0 < ‖v‖ → ‖v‖ ≤ ρ →
        |packet ν z Δ B X Y v - L * leg ν z Δ y v| ≤ ε := by
  have hb := base_pos Δ
  have hr := zero_lt_one.trans_le hR
  let δ := ε / 16 / (1 + R / base Δ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t,ht,hp⟩ := Odd.project h.toRegular hg d hH hr hδ
  obtain ⟨w,hw,h₀⟩ := hy.source h hg hu hc hH hH' hd hR ht
  refine ⟨t,ht,fun ζ hζ => ?_⟩
  obtain ⟨ρ,J,hρ,hJ⟩ := hp (min ζ w) (lt_min hζ hw)
  refine ⟨min ρ H,lt_min hρ hH,fun {B L X Y} hA hs {v} hv hv' => ?_⟩
  obtain ⟨h1,h2⟩ := le_min_iff.mp hv'
  have hL : |L| ≤ R := hs.exists.choose_spec.2.1
  have hn := (hs.shrink (min_le_left ζ w)).probe_le hv (hJ hA.large hv h1)
  have hm := (h₀.shrink (min_le_right ζ w)).probe_le hv (hJ hH' hv h1)
  have hf := (tendsto_probe h.toRegular hg B (hA.inner hv h2)).sub
    ((tendsto_probe h.toRegular hg (1/2) ((hy.admits hH hH' hd).inner hv h2)).const_mul (L / base Δ))
  have hd' : (1 + R / base Δ) * δ = ε / 16 := mul_div_cancel₀ _ (by positivity)
  have hlim := le_of_tendsto hf.abs ((hn.and hm).mono fun _ h =>
    (cancel_common hb hL h.1 h.2).trans_eq hd')
  have hG := (Gap.kernel_bounds h.lower h.upper hv (x := 0) (y := v)
    (by rw [dist_zero_left]; constructor <;> linarith)).1
  have hc' := change_scale (factor_pos Δ hv) hG hε hlim
  change |packet ν z Δ B X Y v - L/base Δ * packet ν z Δ (1/2) [] [y] v| ≤ ε at hc'
  rwa [packet_one h.toRegular hg, ← mul_assoc,div_mul_cancel₀ _ hb.ne'] at hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
