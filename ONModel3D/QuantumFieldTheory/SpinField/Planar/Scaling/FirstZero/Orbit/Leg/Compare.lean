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
open Pole (base base_pos Admits)
open Collision.Ring (factor_pos)

variable {U : Tail} {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ H R ε : ℝ} {d : ℕ} {y : Point 2}

theorem compare (hy : Pole.Unit Δ y) (h : Sample ν S z μ Δ U)
    (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d)
    (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ ζ : ℝ, 0 < ζ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {B L : ℝ} {X Y : List (Point 2)}, Admits H B d X Y →
      Source U ν z Δ H R ζ t B d X Y L →
      ∀ {v : Point 2}, 0 < ‖v‖ → ‖v‖ ≤ ρ →
        |packet U ν z Δ B X Y v - L * leg U ν z Δ y v| ≤ ε := by
  have hb := base_pos Δ
  have hr := zero_lt_one.trans_le hR
  let δ := ε / 16 / (1 + R / base Δ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t,ht,hp⟩ := Odd.project h.toRegular h.grid d hH hr hδ
  obtain ⟨w,hw,h₀⟩ := reference_source hy h hH hH' hd hR ht
  refine ⟨t,ht,fun ζ hζ => ?_⟩
  obtain ⟨ρ,J,hρ,hJ⟩ := hp (min ζ w) (lt_min hζ hw)
  refine ⟨min ρ H,lt_min hρ hH,fun {B L X Y} hA hs {v} hv hv' => ?_⟩
  obtain ⟨h1,h2⟩ := le_min_iff.mp hv'
  have hL : |L| ≤ R := hs.exists.choose_spec.2.1
  have hn := (hs.shrink (min_le_left ζ w)).probe_le hv (hJ hA.large hv h1)
  have hm := (h₀.shrink (min_le_right ζ w)).probe_le hv (hJ hH' hv h1)
  have hf := (tendsto_probe U h.toRegular h.grid B (hA.inner hv h2)).sub
    ((tendsto_probe U h.toRegular h.grid (1/2) ((hy.admits hH hH' hd).inner hv h2)).const_mul (L / base Δ))
  have hd' : (1 + R / base Δ) * δ = ε / 16 := mul_div_cancel₀ _ (by positivity)
  have hlim := le_of_tendsto hf.abs ((hn.and hm).mono fun _ h =>
    (Pole.cancel_common hb hL h.1 h.2).trans_eq hd')
  have hG := (Gap.kernel_bounds h.lower h.upper hv (x := 0) (y := v)
    (by rw [dist_zero_left]; constructor <;> linarith)).1
  have hc' := Pole.change_scale (factor_pos Δ hv) hG hε hlim
  change |packet U ν z Δ B X Y v - L/base Δ * packet U ν z Δ (1/2) [] [y] v| ≤ ε at hc'
  rwa [packet_one U h.toRegular h.grid, ← mul_assoc,div_mul_cancel₀ _ hb.ne'] at hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
