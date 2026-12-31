module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Insert the chosen observer before all the angular steps,
then pass to the strong limits at every node of the fixed grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {α β δ a b : ℝ} {n i : ℕ}

local notation "S₀" => standard h h'
local notation "J₀" => modularConjugation S₀
local notation "U₀" => (fun t => LinearIsometryEquiv.toLinearIsometry (unitary S₀ t))

open Critical MeasureTheory
open Recovery.Plane (space project vacuum)
variable {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {X : ℕ → Field 2 → ℝ} (hX : ∀ i, TraceAction M j b (X i))
    (hj : j (vacuum Q) = Ω) (ha : AngleReach j (standard h h') ht)
    {V : ℕ → ℕ → ℂ → H →L[ℂ] H} (hV : ∀ i, Smooth h h' (hX i).op b (fun k => V k i))

variable {A : H →L[ℂ] H} {Y : ℕ → ℂ → H →L[ℂ] H} (hY : Smooth h h' A a Y)
    {ζ : ℝ → H} (hζ : ∀ s ∈ Icc 0 π, Tendsto (fun k => Y k (s * Complex.I) Ω) atTop (𝓝 (ζ s)))

include hY hj ha hV hζ

set_option maxHeartbeats 1200000 in
theorem follow (hd : 0 < δ) (hn : n*δ = π)
    (hv : ∀ k i, ‖V k i 0 - 1‖ ≤ b-1) :
    ∃ η : ℕ → H, η 0 = ζ 0 ∧
      (∀ i < n, Reach (fun t => unitary S₀ t) ((hX i).op (η i)) (η (i+1)) δ) ∧
      η n = (J₀).push A (traceWord (c := fun _ => b) hX (trail δ n)) ∧
      ∀ i ≤ n, ‖η i - ζ (i*δ)‖ ≤ a * (b^i - 1) := by
  have hΩ : ‖Ω‖ ≤ 1 := by rw [← hj,j.norm_map,Recovery.Plane.norm_vacuum]
  let Z (k : ℕ) := extend (Y k) (V k)
  let B := extend A (fun i => (hX i).op)
  let c := extend a (fun _ : ℕ => b)
  have hz : ∀ k i, Orbit h h' (Z k i) :=
    fun k => extend_orbit (hY.orbit k) fun i => (hV i).orbit k
  have hb : ∀ k i, ‖Z k i 0‖ ≤ c i :=
    fun k => extend_bound (hY.bound k) fun i => (hV i).bound k
  have hs (i) (x : H) : Tendsto (fun k => Z k i 0 x) atTop (𝓝 (B i x)) := by
    cases i with
    | none => exact hY.strong _
    | some i => exact (hV i).strong _
  let w (i k : ℕ) := orbitWord (Z k) Ω (run δ i)
  have hf : Tendsto (w n) atTop (𝓝 ((J₀).push A (traceWord (c := fun _ => b) hX (trail δ n)))) :=
    mixed_limit hY (fun k i => (hV i).orbit k) hn (terminal hX hj ha hV hd hn)
  let η := fun i => limUnder atTop (w i)
  have hh (i) (hi : i ≤ n) : i*δ ≤ π :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd.le).trans_eq hn
  have hc (i) (hi : i ≤ n) : Tendsto (w i) atTop (𝓝 (η i)) := by
    apply tendsto_nhds_limUnder
    rcases hi.eq_or_lt with rfl|h
    · exact ⟨_,hf⟩
    exact cauchySeq_tendsto_of_complete (run_cauchy hΩ hz hb hs hd
      ((mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd).trans_eq hn))
  have hη (i) (hi : i ≤ n) : ‖η i - ζ (i*δ)‖ ≤ a * (b^i - 1) := by
    refine le_of_tendsto ((hc i hi).sub (hζ _ ⟨by positivity,hh i hi⟩)).norm (.of_forall fun k => ?_)
    have he := linked_error hΩ (hY.orbit k) (hY.bound k) (fun j => (hV j).orbit k)
      (fun j => (hV j).bound k) (hv k) (l := trail δ i) (α := i*δ) (run_ordered hd.le (hh i hi))
    rw [trail_length] at he
    exact he
  refine ⟨η,?_,fun i hi => ?_,hf.limUnder_eq,hη⟩
  · have he := hη 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,zero_mul,pow_zero,sub_self,mul_zero] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  refine Reach.closed (U := U₀) hd (compose_limit (fun k => hb k (some i)) (hc i hi.le)
    (hs _ _)) (hc _ hi) ?_
  have hh' := hh (i+1) hi
  rw [Nat.cast_succ] at hh'
  exact step_reach hz hb hd hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
