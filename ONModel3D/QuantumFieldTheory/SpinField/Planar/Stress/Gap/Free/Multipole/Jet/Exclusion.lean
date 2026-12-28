module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Laurent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Pole
import Mathlib.Tactic.Linarith

/-! # Exclusion of all principal terms by radial positivity and spin -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]


variable {F : Section W H} {A : Action W} {δ d : ℝ} {x : W} {z : Point 2}
    {m j : ℕ} {D : W → Prop}

theorem Ready.zero (q : Ready F A δ D j) (h : Family A δ d m F D) (he : Endpoint m d)
    (hδ : 1/2 < δ) (hδ' : δ < 1) (hj : 1 ≤ j) (hc : j = 1 → q.Common)
    (hx : D x) (hz : radius z = 1) : q.value hx hz = 0 := by
  by_contra hn
  have hp := q.primary h hx hz
  have hf := h.radial.primary_floor h.charge_law hp hn
  rcases hj.eq_or_lt with rfl|hj'
  · rw [Nat.cast_one] at hp hf
    rcases he with ⟨_,rfl|rfl⟩|⟨rfl,rfl⟩
    · rcases hf with hf|hf <;> linarith
    · rcases hf with hf|hf <;> linarith
    have hs := h.radial.spinor_bound h.charge_law hp hn (q.spin h (hc rfl) hx hz)
    linarith
  have hj'' : (2:ℝ) ≤ j := by exact_mod_cast hj'
  rcases hf with hf|hf <;> linarith [he.energy]

theorem Ready.gram_zero (q : Ready F A δ D j) (h : Family A δ d m F D) (he : Endpoint m d)
    (hδ : 1/2 < δ) (hδ' : δ < 1) (hj : 2 ≤ j) (hx : D x) (hz : radius z = 1) :
    Tendsto (fun t => t^j * gram F x z t) (𝓝[>] 0) (𝓝 0) := by
  have hz' := q.tendsto hx hz
  rw [q.zero h he hδ hδ' (by omega) (by intro; omega) hx hz] at hz'
  simpa only [Submodule.coe_zero,inner_zero_left,real_inner_smul_left,gram] using!
    hz'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := F.val x ((1/2:ℝ) • z)))

theorem Family.simple [CompleteSpace H] (h : Family A δ d m F D)
    (he : Endpoint m d) (hδ : 1/2 < δ) (hδ' : δ < 1)
    (hr : ∀ ⦃x z⦄, D x → radius z = 1 → Laurent (gram F x z)) :
    Ready F A δ D 1 := by
  have q3 : Ready F A δ D 3 := h.ready fun _ _ hx hz => (hr hx hz).cubic
  have h3 {x z} (hx : D x) (hz : radius z = 1) :=
    q3.gram_zero h he hδ hδ' (by decide) hx hz
  have q2 : Ready F A δ D 2 := h.ready fun _ _ hx hz => (hr hx hz).quadratic (h3 hx hz)
  have h2 {x z} (hx : D x) (hz : radius z = 1) :=
    q2.gram_zero h he hδ hδ' (by decide) hx hz
  exact h.ready fun _ _ hx hz => (hr hx hz).linear (h3 hx hz) (h2 hx hz)

theorem Ready.norm_limit (q : Ready F A δ D 1) (h : Family A δ d m F D)
    (he : Endpoint m d) (hδ : 1/2 < δ) (hδ' : δ < 1)
    (hc : q.Common) (hx : D x) (hz : radius z = 1) :
    Tendsto (fun t : ℝ => t * ‖F.val x (t • z)‖) (𝓝[>] 0) (𝓝 0) := by
  have ht := (q.tendsto hx hz).norm
  rw [q.zero h he hδ hδ' le_rfl (fun _ => hc) hx hz,Submodule.coe_zero,norm_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [pow_one,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < t from ht')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
