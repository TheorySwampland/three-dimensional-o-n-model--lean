module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.General

/-! At fixed charges only finitely many matrix entries contribute to
the remote allocation, so entrywise convergence suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Filter QFTInfra.Foundation
open Cloud (Stage cluster)
open Collision.Projection (coefficient lead tail)
open scoped Topology

theorem continuous_contract (k : ℕ) (v w : ℝ × ℝ) : Continuous (contract k v w) := by
  unfold contract couple Coupled.product Evolution.combine
  fun_prop

theorem tendsto_contract {ι : Type*} {L : Filter ι} {F : ι → Matrix} {G : Matrix}
    (k : ℕ) (v w : ℝ × ℝ)
    (ht : ∀ c i j l, Tendsto (fun a => F a c i j l) L (𝓝 (G c i j l))) :
    Tendsto (fun a => contract k v w (F a)) L (𝓝 (contract k v w G)) := by
  have hf : Tendsto F L (𝓝 G) :=
    tendsto_pi_nhds.mpr fun c => tendsto_pi_nhds.mpr fun i =>
      tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr (ht c i j)
  exact ((continuous_contract k v w).tendsto G).comp hf

theorem pair_eq_at (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (k : ℕ) (s R : ℝ)
    (a : Stage) (i j : Site) :
    pairAt ν z Γ k s R a i j = ∑ c : Bool, ∑ d : Bool,
      endpointAt ν z Γ k s R a [(c,i),(d,j)] [(!c,i),(!d,j)] := by
  unfold pairAt Probe.mark
  rw [Finset.sum_comm]

theorem pair_eq (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (s R : ℝ)
    (a : Stage) (i j : Site) :
    pair ν z Δ k s R a i j = ∑ c : Bool, ∑ d : Bool,
      endpoint ν z Δ k s R a [(c,i),(d,j)] [(!c,i),(!d,j)] :=
  pair_eq_at ν z (Ring.homogeneous Δ) k s R a i j

theorem tendsto_marked {ν : State} {z : UnitFn} {Δ s R : ℝ} {k : ℕ} {x y : Point 2}
    {i j : Stage → Site}
    (ht : ∀ c d : Bool, Tendsto
      (fun a => endpoint ν z Δ k s R a [(c,i a),(d,j a)] [(!c,i a),(!d,j a)])
      (cluster : Filter Stage) (𝓝 (coefficient k * contract k (lead s) (tail s)
        (continuum ν z Δ R [(c,x),(d,y)] [(!c,x),(!d,y)])))) :
    Tendsto (fun a => pair ν z Δ k s R a (i a) (j a)) (cluster : Filter Stage)
      (𝓝 (marked ν z Δ k s R x y)) := by
  simp only [pair_eq, marked, Finset.mul_sum]
  exact tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ => ht c d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
