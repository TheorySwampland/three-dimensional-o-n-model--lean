module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After clipping, the angular products meet all the conditions
of the discrete convexity argument. The error at the last node
is precisely the error in the approximating source vector. -/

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
    (hj : j (vacuum Q) = Ω) (ha : AngleReach j (standard h h') ht)
    {A : H →L[ℂ] H} {Y : ℕ → ℂ → H →L[ℂ] H}
    (hY : Smooth h h' A ‖A‖ Y)
    {ζ : ℝ → H} (hζ : ∀ s ∈ Icc 0 π, Tendsto (fun k => Y k (s * Complex.I) Ω) atTop (𝓝 (ζ s)))
    {L c : ℝ} {ξ : H} {V : ℕ → Field 2 → ℝ}

theorem op_eq {X Z : Field 2 → ℝ} (hX : TraceAction M j b X) (hZ : TraceAction M j b Z)
    (he : X = Z) : hX.op = hZ.op := by
  subst Z
  rfl

include hj ha hY hζ

set_option maxHeartbeats 1400000 in
theorem fit (hn : 0 < n) (hξ : A ξ = 0)
    (hV : ∀ i ≤ n, TraceAction M j ((1+π)*L) (V i))
    (hD : ∀ i < n, TraceAction M j ((π/n)*L) (fun w => V (i+1) w - V i w))
    (hz : MemLp (fun w => exp ((π/n) * ∑ i ∈ Finset.range n, V i (tiltField (i*(π/n)) w)))
      2 Q.toMeasure)
    (he : ‖j (expVector hz) - ξ‖ ≤ exp (-c*L^2)) :
    Separate.Chain M j U₀ ζ ‖A‖ c L n := by
  let d := π/(n:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hk : (n:ℝ)*d = π := mul_div_cancel₀ _ (by positivity)
  let W := fun i => V (min i n)
  let b := exp (d*((1+π)*L))
  have hW (i) : TraceAction M j b (factors W d i) :=
    (hV _ (min_le_right _ _)).exponential hd.le
  have hΔ (i) : ‖(hW i).op - 1‖ ≤ b-1 :=
    TraceAction.change h' hj (hV _ (min_le_right i n)) hd.le
  choose P hP hB using fun i => smooth_change h h' (hW i).op_mem (hW i).op_self (hΔ i)
  obtain ⟨η,h₀,hη,hend,hbound⟩ := follow hW hj ha (V := fun k i => P i k) hP hY hζ hd hk
    (fun k i => hB i k)
  refine ⟨V,η,hV,hD,h₀,fun i hi => ?_,?_,fun i _ hi => ?_⟩
  · have he' : W i = V i := by simp only [W,min_eq_left hi.le]
    have hop : (hW i).op = ((hV i hi.le).exponential hd.le).op := by
      exact op_eq (hW i) _ (congrArg (fun f : Field 2 → ℝ => fun w => exp (d * f w)) he')
    have hstep := hη i hi
    rwa [hop] at hstep
  · have hx : MemLp (fun w => exp (d * ∑ i ∈ Finset.range n, W i (tiltField (i*d) w))) 2
        Q.toMeasure := by
      simp only [W,limited]
      exact hz
    have hv : expVector hx = expVector hz := expVector_congr _ _ (.of_forall fun w =>
      congrArg (d * ·) (limited V d n w))
    rw [hend,reverse_trace hW hj ha (V := fun k i => P i k) hP hd hk,trace_value W hW hx,hv,
      UniqueCFT.Entropy.PulseWord.Algebra.Conjugation.push_apply,
      UniqueCFT.Entropy.PulseWord.Algebra.Conjugation.twice,LinearIsometryEquiv.norm_map]
    have hn' := A.le_opNorm (j (expVector hz) - ξ)
    rw [map_sub,hξ,sub_zero] at hn'
    exact hn'.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  · refine (hbound i hi).trans_eq ?_
    unfold b
    rw [← Real.exp_natCast_mul,show (i:ℝ)*(d*((1+π)*L)) = i*d*(1+π)*L by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
