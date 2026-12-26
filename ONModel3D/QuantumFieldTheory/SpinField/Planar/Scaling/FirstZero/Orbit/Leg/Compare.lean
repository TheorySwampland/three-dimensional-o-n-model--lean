module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Compare

/-! The same inner coefficient approximates both packet averages.
Cancel it before taking the lattice limit. The radius of validity
is uniform over the second exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Pole (Admits)

variable {U : Tail} {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ H R ε : ℝ} {d : ℕ} {y : Point 2}

private theorem change_scale_at {a c G F L B K : ℝ} (hK : 0 < K)
    (hF : 0 < F) (hG : F ≤ K * G) (hε : 0 < ε)
    (ha : |a/F - L/B * (c/F)| ≤ ε/K) :
    |a/G - L/B * (c/G)| ≤ ε := by
  have hfg := (div_le_iff₀' hK).mpr hG
  have hg : 0 < G := (div_pos hF hK).trans_le hfg
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hF,div_le_iff₀ hF] at ha
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hg,div_le_iff₀ hg]
  rw [show ε/K*F = ε*(F/K) by ring] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left hfg hε.le)

theorem compare_at (hy : UnitAt Γ y) (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K)
    (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d)
    (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ ζ : ℝ, 0 < ζ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {B L : ℝ} {X Y : List (Point 2)}, Admits H B d X Y →
      SourceAt U ν z Γ H R ζ t B d X Y L →
      ∀ {v : Point 2}, 0 < ‖v‖ → ‖v‖ ≤ ρ → Admissible Γ K v →
        |packetAt U ν z Γ B X Y v - L * legAt U ν z Γ y v| ≤ ε := by
  have hb := base_pos_at Γ
  have hr := zero_lt_one.trans_le hR
  let δ := ε / K / (1 + R / baseAt Γ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t,ht,hp⟩ := Odd.project_at h.control d hH hr hδ
  obtain ⟨w,hw,h₀⟩ := reference_source_at hy h hH hH' hd hR ht
  refine ⟨t,ht,fun ζ hζ => ?_⟩
  obtain ⟨ρ,J,hρ,hJ⟩ := hp (min ζ w) (lt_min hζ hw)
  refine ⟨min ρ H,lt_min hρ hH,fun {B L X Y} hA hs {v} hv hv' ha => ?_⟩
  obtain ⟨h1,h2⟩ := le_min_iff.mp hv'
  have hL : |L| ≤ R := hs.exists.choose_spec.2.1
  have hn := (hs.shrink (min_le_left ζ w)).probe_le h.along hv (hJ hA.large hv h1)
  have hm := (h₀.shrink (min_le_right ζ w)).probe_le h.along hv (hJ hH' hv h1)
  have hf := (tendsto_probe_at U h.toSeparatedBound Γ B (hA.inner hv h2)).sub
    ((tendsto_probe_at U h.toSeparatedBound Γ (1/2) ((hy.admits hH hH' hd).inner hv h2)).const_mul
      (L / baseAt Γ))
  have hd' : (1 + R / baseAt Γ) * δ = ε / K := mul_div_cancel₀ _ (by positivity)
  have hlim := le_of_tendsto hf.abs ((hn.and hm).mono fun _ h =>
    (Pole.cancel_common hb hL h.1 h.2).trans_eq hd')
  have hc := change_scale_at hK (Γ.pos hv) ha hε hlim
  change |packetAt U ν z Γ B X Y v - L/baseAt Γ * packetAt U ν z Γ (1/2) [] [y] v| ≤ ε at hc
  rwa [packet_one_at U h.toSeparatedBound Γ, ← mul_assoc,div_mul_cancel₀ _ hb.ne'] at hc

theorem compare (hy : Pole.Unit Δ y) (h : Sample ν S z μ Δ U)
    (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d)
    (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ ζ : ℝ, 0 < ζ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {B L : ℝ} {X Y : List (Point 2)}, Admits H B d X Y →
      Source U ν z Δ H R ζ t B d X Y L →
      ∀ {v : Point 2}, 0 < ‖v‖ → ‖v‖ ≤ ρ →
        |packet U ν z Δ B X Y v - L * leg U ν z Δ y v| ≤ ε := by
  obtain ⟨t,ht,hT⟩ := compare_at (general_unit hy) h.general (by norm_num : (0:ℝ) < 16)
    hH hH' hd hR hε
  have ha := admissible (Ring.homogeneous Δ) 16
  rw [approach_power h.toRegular] at ha
  obtain ⟨δ,hδ,hA⟩ := Metric.mem_nhdsWithin_iff.mp ha
  refine ⟨t,ht,fun ζ hζ => ?_⟩
  obtain ⟨ρ,hρ,hp⟩ := hT ζ hζ
  refine ⟨min ρ (δ/2),lt_min hρ (half_pos hδ),fun {B L X Y} hx hs {v} hv hv' => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hv'
  exact hp hx hs hv h₁ (hA ⟨Metric.mem_ball.mpr
    ((dist_zero_right v).trans_lt (h₂.trans_lt (half_lt_self hδ))),norm_pos_iff.mp hv⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
