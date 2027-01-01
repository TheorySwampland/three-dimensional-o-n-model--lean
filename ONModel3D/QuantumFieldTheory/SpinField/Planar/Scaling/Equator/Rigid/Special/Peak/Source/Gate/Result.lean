module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At every angular order used in the rectangular integration,
split the multiplier into a radial term and a term vanishing to
first order at the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Real Motion Critical Stress.Fixed
open Final.Moment (Weight Minor)
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point)

theorem result :
    ∃ C ≥ (1:ℝ), ∀ (F : Frame) {A t s ε u : ℝ} {x₀ v₀ : Point 2},
      0 < A → 0 < s → 0 < ε → 0 ≤ u → A ≤ ‖x₀+A • v₀‖/100 → √s*u*A ≤ 1 →
      ∀ j ≤ (6:ℕ), ∀ V : Fin j → Point 2, (∀ i, ‖V i‖ ≤ 1) →
      let x := x₀+A • v₀
      ∃ J K : Site → ℝ, Weight F (scale t s u x) (origin s u x) J ∧
        Minor F (scale t s u x) (origin s u x) K ∧ ∀ z,
        iteratedFDeriv ℝ j (fun v : Point 2 =>
          movingGate s ε (lengthLog t s (x₀+A • v) u) (F.position z)) v₀ V = C*(J z+K z) := by
  obtain ⟨C,hC,h⟩ := uniform smooth (R := 100) (by norm_num) 6
  have hc : 0 < C := by linarith only [hC]
  have hp : 0 < 24*C := by positivity
  refine ⟨24*C,by linarith only [hC],?_⟩
  intro F A t s ε u x₀ v₀ ha hs hε hu hx hr j hj V hV x
  let g := fun d => iteratedFDeriv ℝ j (model d) 0 V
  let f := fun z => g (physical s ε t u A x (F.position z))
  let r := fun z => g (radial s ε t u A x (F.position z))
  have hd := data t hs hε hu ha hx hr
  have he (z) : |r z| ≤ C := (h j hj _ (hd (F.position z)).2.1 V hV).1
  refine ⟨fun z => r z / (24*C),fun z => (f z-r z) / (24*C),⟨?_,?_⟩,?_,?_⟩
  · intro z
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [he z,hC]
  · intro z y _ _ hy
    unfold r
    rw [radial_eq _ _ _ _ _ _ hy]
  · intro z
    obtain ⟨hz,hh,hw⟩ := hd (F.position z)
    have h₁ : |f z| ≤ C := (h j hj _ hz V hV).1
    have h₂ : |f z - r z| ≤ C * (24 * (‖F.position z‖ / (scale t s u x * depth (origin s u x)))) :=
      ((h j hj _ hz V hV).2 _ hh).trans (mul_le_mul_of_nonneg_left hw hc.le)
    rw [abs_div,abs_of_pos hp,le_min_iff,div_le_iff₀ hp,div_le_iff₀ hp]
    constructor
    · have hh := abs_sub_le (f z) 0 (r z)
      rw [sub_zero,zero_sub,abs_neg] at hh
      linarith only [hh,he z,h₁,hC]
    exact h₂.trans_eq (by change _ = ‖_‖ / (_ * depth _) * _; ring)
  intro z
  rw [derivative hs hε]
  change f z = _
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end
