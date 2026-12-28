module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Compare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Compare

/-! The common projected coefficient cancels against the reference leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open Pole (Admits)
open FirstZero.Orbit.Leg (change_scale_at)

variable {U : Tail} {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {H R ε : ℝ} {d : ℕ} {y : Point 2}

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
  obtain ⟨t,ht,hp⟩ := Return.Odd.project_at h.control d hH hr hδ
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
