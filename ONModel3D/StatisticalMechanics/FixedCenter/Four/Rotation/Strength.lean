module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Radius
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Angular

/-! Logarithmic velocities of the two angular couplings at each leaf. At strictly positive strengths the initial chart can use all edge weights one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

open Filter
open scoped Topology

variable {V E : Type}

theorem deriv_table [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (t : E → ℝ) {J : ℝ → E → ℝ} {d : E → ℝ} {θ : ℝ}
    (hJ : ∀ e, 0 < J θ e)
    (hd : ∀ e, HasDerivAt (fun φ => J φ e) (d e * J θ e) θ) :
    HasDerivAt (fun φ => Moderate.Exchange.tableGain u v (J φ) t 1)
      (∑ e, Arrow.slope u v (J θ) t e * d e) θ := by
  let f (φ : ℝ) (e : E) := log (J φ e)
  have hf : HasDerivAt f d θ :=
    hasDerivAt_pi.mpr fun e => ((hd e).log (hJ e).ne').congr_deriv
      (mul_div_cancel_right₀ _ (hJ e).ne')
  have hp : ∀ᶠ φ in 𝓝 θ, ∀ e, 0 < J φ e :=
    eventually_all.mpr fun e => (hd e).continuousAt.eventually (lt_mem_nhds (hJ e))
  have he : ∀ᶠ φ in 𝓝 θ, Flow.scaled 1 (f φ) = J φ := by
    filter_upwards [hp] with φ hφ
    exact funext fun e => (one_mul _).trans (exp_log (hφ e))
  have h := Flow.derivative_scaled u v (A := 1) (fun _ => zero_le_one) t hf
  rw [he.self_of_nhds] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [he] with φ hφ
  rw [hφ]

variable {N : ℕ+} (G : Graph N V E)

def strength (s : ℝ) (x : Snapshot N V E) :=
  Leaf.strength (G.amp x.1 true) s (G.T x.1 s x.2 true)

def speed (s : ℝ) (x : Snapshot N V E) (a : Leaf.Bond E) :=
  -s * leafRate G s x a.1 / G.T x.1 s x.2 true a.1 -
    if a.2 then spinRate G x.1 a.1 else 0

theorem strength_pos {s : ℝ} (hs : 0 < s) (x : Snapshot N V E)
    (ha : Leaf.Pos (G.amp x.1 true)) (hT : Leaf.Pos (G.T x.1 s x.2 true)) :
    ∀ e, 0 < strength G s x e := by
  rintro ⟨i,p⟩
  cases p
  · exact div_pos (hT i) hs
  · exact mul_pos (ha i) (hT i)

theorem deriv_strength (s : ℝ) (x : Snapshot N V E) (θ : ℝ)
    (ha : Leaf.Pos (G.amp (turn G θ x.1) true))
    (hT : Leaf.Pos (G.T (turn G θ x.1) s x.2 true)) (e : Leaf.Bond E) :
    HasDerivAt (fun φ => strength G s (snapshot G φ x) e)
      (speed G s (snapshot G θ x) e * strength G s (snapshot G θ x) e) θ := by
  rcases e with ⟨i,p⟩
  have h := deriv_T G s x θ i (hT i)
  have he := hT i
  cases p
  · refine (h.div_const s).congr_deriv ?_
    simp only [speed, strength, Leaf.strength, snapshot, Bool.false_eq_true, ↓reduceIte, sub_zero]
    rw [← mul_div_assoc, div_mul_cancel₀ _ he.ne']
  · refine ((deriv_amp G x.1 θ i (ha i)).mul h).congr_deriv ?_
    simp only [speed, strength, Leaf.strength, snapshot, ↓reduceIte]
    rw [sub_mul, mul_left_comm (_ / _), div_mul_cancel₀ _ he.ne']
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end
