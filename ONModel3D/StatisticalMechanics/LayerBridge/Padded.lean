module

public import ONModel3D.StatisticalMechanics.LayerBridge.Reverse
public import ONModel3D.StatisticalMechanics.LayerBridge.Upper
public import ONModel3D.StatisticalMechanics.LayerBridge.Conditional
public import ONModel3D.StatisticalMechanics.LayerBridge.Interval
import Mathlib.Tactic.Linarith

/-! Endpoint comparison at fixed width, combining the norm bound on
the middle steps and the Markov trial law for the denominator. See
ising-ii/lateral.md, lines 57–79. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β)

open Lateral

def endpointTest (r : ℕ) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => endpoint D hβ r (fun i => σ i.val),
    (endpoint D hβ r).continuous.comp (continuous_pi fun i => continuous_apply i.val)⟩

def endpointMean (r : ℕ) (μ : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  ∫ σ, endpointTest D hβ r σ ∂μ.toMeasure

theorem continuous_endpointMean (r : ℕ) : Continuous (endpointMean D hβ r) :=
  ProbabilityMeasure.continuous_integral_continuousMap _

theorem endpoint_row (r : ℕ) (s : ℤ) (σ : SpinConfiguration N) :
    endpoint D hβ r (rowAt D.k D.B s σ) =
      endpointTest D hβ r (shift (Pi.single D.k s) σ) := by
  change endpoint D hβ r _ = endpoint D hβ r (fun i => shift (Pi.single D.k s) σ i.val)
  apply congrArg (endpoint D hβ r)
  funext i
  exact congrArg σ (add_comm _ _)

theorem integral_endpoint_row (r : ℕ) (s : ℤ) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    (∫ σ, endpoint D hβ r (rowAt D.k D.B s σ) ∂μ.toMeasure) =
      endpointMean D hβ r (translate (Pi.single D.k s) μ) := by
  simp_rw [endpoint_row,endpointMean,integral_translate _ _ (endpointTest D hβ r).continuous]

variable (U : ℤ → C(D.Row × D.Row,ℝ)) (c : ℤ → ℝ) (s : ℤ) (m r : ℕ)
    (h : ∀ l ∈ Finset.range m, BoundedStep (spin N D.B hβ) (U (s+l)) (c (s+l)))
    {L : ℕ} (hL : D.B = face D.k L)
include h hL

theorem ratio_le (x y : D.Row) :
    let A := spin N D.B hβ
    A.pairing (power A r x) (run A U s m (power A r y)) / power A (r+m+r+1) x y ≤
      Real.exp ((∑ l ∈ Finset.range m, c (s+l)) + m * (12 * |D.β| * rim D.k L) +
        endpoint D hβ r x + endpoint D hβ r y) := by
  refine (power_upper (spin N D.B hβ) U c s m r h x y).trans (Real.exp_le_exp.mpr ?_)
  have hp := power_lower D hβ r m x y
  rw [show r+(r+m)+1=r+m+r+1 by omega] at hp
  rw [endpoint_apply,endpoint_apply]
  have hs := mul_le_mul_of_nonneg_left (speed_le_increment D hβ hL) (Nat.cast_nonneg (α := ℝ) m)
  linarith only [hp,hs]

theorem gate_padded_le (σ : SpinConfiguration N) :
    let t := s - (r:ℤ) - 1
    let n := r+m+r
    let Λ := column D.k D.B (t+1) n
    let Ω := column D.k D.B t (n+2)
    (∫ η, product D.k D.B U s m (fillRegion Λ σ η) * gateDensity D.β Λ Ω σ η
      ∂reference N Λ) ≤ Real.exp ((∑ l ∈ Finset.range m, c (s+l)) +
        m * (12 * |D.β| * rim D.k L) + endpoint D hβ r (rowAt D.k D.B t σ) +
        endpoint D hβ r (rowAt D.k D.B (s+m+r+1) σ)) := by
  intro t n Λ Ω
  have he := integral_gate hβ D.flat t n σ (pad U s m)
  dsimp only at he
  rw [show t+1=s-(r:ℤ) by unfold t;omega,show t+n+2=s+m+r+1 by unfold t n; omega] at he
  rw [product_pad,pairing_pad] at he
  rw [show Λ = column D.k D.B (s-r) n by unfold Λ t; rw [sub_add_cancel],he]
  exact ratio_le D hβ U c s m r h hL _ _

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
