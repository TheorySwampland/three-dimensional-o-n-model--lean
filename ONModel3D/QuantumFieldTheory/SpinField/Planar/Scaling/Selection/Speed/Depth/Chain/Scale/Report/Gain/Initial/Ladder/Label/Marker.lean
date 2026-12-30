module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Label.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Label.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sine error and the spatial variation of the arm can both be paid at a prescribed relative tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label

open MeasureTheory StatisticalMechanics Filter
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (FreeReference)
open Critical (RealTest)
open NonGaussian (betaChi)
open Thermal.Dose (arm)
open Recovery.Layer.Match
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {α C K A B b V e t δ a ζ η : ℝ} {ψ : RealTest}
    {l d : ℕ} {F : Fin 2 → Ω → ℝ}

private theorem ratio_close {x y z w : ℝ} (hx : 0 < x) (hw : 0 < w) (ha : 0 < a)
    (hy : |y-a*x| ≤ 3*a*ζ*x) (hz : |z-w*y| ≤ w*a*ζ*x) (hη : 4*ζ ≤ η) :
    |z/x - w*a| ≤ w*a*η := by
  rw [show z/x - w*a = (z-w*(a*x))/x by field_simp,abs_div,abs_of_pos hx,
    div_le_iff₀ hx]
  refine (abs_sub_le _ (w*y) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos hw]
  linarith only [hz,mul_le_mul_of_nonneg_left hy hw.le,mul_le_mul_of_nonneg_right hη
    (show 0 ≤ w*a*x by positivity)]

private theorem marker_ratio (r : Rates ν K A B) (g : Growth ν α C)
    (hn : ∀ x, 0 ≤ ψ x) (he : 0 < e) (ht : 0 < t)
    (ha : 0 < a) (hζ : 0 < ζ) (hz : ζ ≤ 1) (hη : 4*ζ ≤ η)
    (hl : 1 ≤ l) (hd : l ≤ d) (hw : 16*K^2*C ≤ (d:ℝ)/l)
    (hu : Profile ν l b V (Stair.flat ν l)) (hv : Profile ν l b V (Stair.window ν l ψ))
    (hm : |mean ψ l-a| ≤ a*ζ) {h : ℝ}
    (hh : ∀ x ∈ box l, h ≤ arm betaChi (box d) x ∧ arm betaChi (box d) x ≤ (1+ζ)*h)
    (hf : VectorTest (box l) F)
    (hF : (∫ σ, |F 0 σ - e * Real.sin (t * Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ) 0 σ)|
      ∂ν.toMeasure) ≤ δ)
    (hs : K*(δ+2*e*t^2*(C*V^2)) ≤ e*t*(2*a*ζ*(b/(64*C)))/2) :
    let U := Recovery.Layer.Match.magnetic (box l) (Stair.flat ν l)
    0 < response betaChi (box d) U ∧ |ratio betaChi (box d) F U - e*t*a| ≤ e*t*a*η := by
  intro U
  have hk := zero_lt_one.trans_le r.constant
  have hc := g.constant_pos
  have hb := hu.pos
  have hρ := div_pos (leg_pos g.free d) (leg_pos g.free l)
  have hlow := hu.lower g hl hd
  have hx : 0 < response betaChi (box d) U := lt_of_lt_of_le (by positivity) hlow
  refine ⟨hx,ratio_close hx (mul_pos he ht) ha (response_close hn ha hζ hz hm hu hv hh hx.le) ?_ hη⟩
  have hy := VectorTest.magnetic (box l) (Stair.window ν l ψ)
  have hl' := Critical.Cut.box_subset hd
  have hμ := (FreeReference.full g.free (box d)).inside _ hl'
  have ht' := sine_remainder (hf.continuous 0) (hy.continuous 0) he.le (hv.second g hl 0) hF
  have ho := first_upper hμ.window hl' (hf.sub hy (e*t))
    (fun x => full_wire g hl hd hw (r.magnetic 0 l d hl hd) x 0)
    (mul_pos hk hρ).le ht'
  rw [hf.response_sub hy hμ.window hl'] at ho
  refine ho.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hs hρ.le,mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ e*t*a*ζ by positivity)]

/-- The target amplitude is fixed before either of the two length scales. -/
theorem amplitudes (r : Rates ν K A B) (g : Growth ν α C) (h₀ : 0 < ψ 0)
    (hn : ∀ x, 0 ≤ ψ x) (he : 0 < e) (hη : 0 < η) :
    ∃ b V : ℝ, ∃ t₀ > (0:ℝ), ∀ t > (0:ℝ), t ≤ t₀ →
      ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∃ l₀ : ℕ,
      ∀ᶠ q : ℕ in atTop, ∀ {l : ℕ} {F : Fin 2 → Ω → ℝ}, 1 ≤ l → l₀ ≤ l →
        VectorTest (box l) F →
        (∫ σ, |F 0 σ - e * Real.sin (t * Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ) 0 σ)|
          ∂ν.toMeasure) ≤ δ →
        Profile ν l b V (Stair.flat ν l) ∧ ∃ n : ℕ, q ≤ n ∧ n < 2*q ∧
          let U := Recovery.Layer.Match.magnetic (box l) (Stair.flat ν l)
          let D := box (2*(n+1)*l)
          0 < response betaChi D U ∧ |ratio betaChi D F U - a| ≤ a*η := by
  let ζ := min 1 (η/4)
  have hz : 0 < ζ := lt_min one_pos (by positivity)
  have hz' : 4*ζ ≤ η := by linarith only [show ζ ≤ η/4 from min_le_right ..]
  obtain ⟨a,ha,l₀,hm⟩ := stable_mean h₀ hn hz
  obtain ⟨b,V,hb,hp⟩ := Stair.profiles g h₀ hn
  have hc := g.constant_pos
  have hk := zero_lt_one.trans_le r.constant
  obtain ⟨t₀,ht₀,h⟩ := marker_parameters he
    (show 0 < 2*a*ζ*(b/(64*C)) by positivity) hk (show 0 ≤ C*V^2 by positivity)
  refine ⟨b,V,t₀,ht₀,?_⟩
  intro t ht ht'
  obtain ⟨δ,hδ,hs⟩ := h t ht ht'
  refine ⟨e*t*a,by positivity,δ,hδ,l₀,?_⟩
  filter_upwards [select r g hz,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (16*K^2*C)] with q hq hw
  intro l F hl hl' hf hF
  obtain ⟨hu,hv⟩ := hp l hl
  obtain ⟨n,hn₁,hn₂,u,hh⟩ := hq l hl
  have hw' : 16*K^2*C ≤ ((2*(n+1)*l:ℕ):ℝ)/l := by
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hl).ne']
    exact hw.trans (Nat.cast_le.mpr (by omega))
  exact ⟨hu,n,hn₁,hn₂,marker_ratio r g hn he ht ha hz (min_le_left ..) hz' hl
    (Nat.le_mul_of_pos_left _ (by positivity)) hw' hu hv (hm l hl') hh hf hF hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label
end
