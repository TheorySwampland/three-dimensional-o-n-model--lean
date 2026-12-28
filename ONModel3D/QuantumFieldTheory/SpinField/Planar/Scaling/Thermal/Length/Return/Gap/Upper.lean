module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Radius
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Shell.Valid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Shell
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Upper

/-! Compare the negative patch with its first variation at the fixed
mesh index. Both empty-stack terms use the same free row as the
deformed test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap

open Collision Filter QFTInfra.Foundation Replica
open Collision.Ring (Stack)
open Collision.Gap (Setting front valid_of_profile patchAt gain deficit half_error test_error)
open Cloud (Stage fine spot atom smooth_spot)
open Collision.Odd (level level_range)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {C M t u α : ℝ} {y v : Point 2}

theorem step_at (hS : Setting y v u α) (h : Control ν z Γ)
    (hC : 256 ≤ C) (hr : Γ.Comparable (α*u) C) (hc : Return.Odd.CapacityAt ν z Γ C M)
    (ht : 0 < t) (hsmall : M*t ≤ 1/8) {L : Filter Stage}
    (hl : L ≤ fine) (hn : Tendsto Prod.snd L Γ.net) :
    ∀ᶠ a : Stage in L, ∀ p ∈ (spot 0 a).support, ∀ q ∈ (spot 0 a).support,
      ∀ v' ∈ (spot v a).support, ∀ y' ∈ (spot y a).support, ∀ b c d e : Bool,
      |(Stack.empty.push (α*u) (patchAt Γ v u α) (-t)).read (ν a.2) z a.2 [(b,p),(c,q)] [(d,v'),(e,y')] -
        (Stack.empty.read (ν a.2) z a.2 [(b,p),(c,q)] [(d,v'),(e,y')] +
          -t * (patchAt Γ v u α).sum a.2
            (Stack.empty.mark (ν a.2) z a.2 [(b,p),(c,q)] [(d,v'),(e,y')]))| ≤
        Layer.penalty 2 1 * (M*t)^2 * (32^4 * Γ.rate (α*u) * Γ.rate 1) := by
  have hR : ∀ r ∈ ({1, α*u} : Finset ℝ), 0 < r := by
    simp [hS.mul_pos]
  have hv := valid_of_profile
    (Return.Odd.shell_profile_at h hC v norm_one hS.mul_pos hr) ht hsmall
  have he := Return.Odd.step hv h hc hR
  filter_upwards [hn.eventually he,
    ((smooth_spot 0).located (u/8) (div_pos hS.pos (by norm_num))).filter_mono hl,
    ((smooth_spot v).located (α*u/8) (div_pos hS.mul_pos (by norm_num))).filter_mono hl,
    ((smooth_spot y).located (1/8) (by norm_num)).filter_mono hl]
      with a ha h₀ hv hy p hp q hq v' hv' y' hy' b c d e
  obtain ⟨hf,hm⟩ := front hS Γ t (h₀ p hp) (h₀ q hq) (hv v' hv') (hy y' hy') b c d e
  have hh := ha (d := 2) (Collision.Odd.level_range a.2 1 1 (α*u)) hf le_rfl le_rfl
  rwa [hm, abs_neg, abs_of_pos ht] at hh

theorem upper_at (hS : Setting y v u α) (h : Control ν z Γ)
    (hC : 256 ≤ C) (hr : Γ.Comparable (α*u) C) (hc : Return.Odd.CapacityAt ν z Γ C M)
    (ht : 0 < t) (hsmall : M*t ≤ 1/8) {L : Filter Stage}
    (hl : L ≤ fine) (hn : Tendsto Prod.snd L Γ.net) :
    ∀ᶠ a : Stage in L,
      t * (patchAt Γ v u α).sum a.2
        (fun w => gain (ν a.2) z a.2 (spot 0 a) (spot v a) (spot y a) (atom w)) ≤
      deficit (ν a.2) z a.2 (spot 0 a) (spot 0 a) (spot v a) (spot y a) +
        8 * (Layer.penalty 2 1 * (M*t)^2 * (32^4 * Γ.rate (α*u) * Γ.rate 1)) := by
  filter_upwards [step_at hS h hC hr hc ht hsmall hl hn] with a hs
  let D := patchAt Γ v u α
  let S := Stack.empty.push (α*u) D (-t)
  have hx : Cloud.Prob (spot 0 a) := Cloud.cube_prob ..
  have hv : Cloud.Prob (spot v a) := Cloud.cube_prob ..
  have hy : Cloud.Prob (spot y a) := Cloud.cube_prob ..
  have he := test_error hx hv hy (F := S.read (ν a.2) z a.2)
    (G := fun P N => Stack.empty.read (ν a.2) z a.2 P N +
      -t * D.sum a.2 (Stack.empty.mark (ν a.2) z a.2 P N)) hs
  rw [test_variation (h.free a.2)] at he
  exact half_error (test_nonneg S (h.free a.2) z a.2 hx.1 hv.1 hy.1) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap
