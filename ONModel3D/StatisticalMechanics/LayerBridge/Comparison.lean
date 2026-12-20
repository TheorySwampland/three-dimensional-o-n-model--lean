module

public import ONModel3D.StatisticalMechanics.LayerBridge.Padded
public import ONModel3D.StatisticalMechanics.LayerBridge.Update
import Mathlib.Tactic.Ring

/-! Finite version of the parallel-layer test in ising-ii/lateral.md,
lines 57–79. Both side-wall costs vanish per site at fixed r and m
when the width tends to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β)

open Lateral

variable {μ : ProbabilityMeasure (SpinConfiguration N)}

def rimFactor (β : ℝ) (r m : ℕ) : ℝ := 12 * |β| * ((r+m+r+1:ℕ) + (m:ℝ))

theorem log_product_le {L : ℕ} (hL : D.B = face D.k L)
    (hg : IsGibbsState D.β μ) (U : ℤ → C(D.Row × D.Row,ℝ)) (c : ℤ → ℝ) (s : ℤ) (m r : ℕ)
    (h : ∀ l ∈ Finset.range m, BoundedStep (spin N D.B hβ) (U (s+l)) (c (s+l)))
    (hf : ∀ σ, 0 < product D.k D.B U s m σ) :
    (∫ σ, Real.log (product D.k D.B U s m σ) ∂μ.toMeasure) ≤
      (∑ l ∈ Finset.range m, c (s+l)) + rimFactor D.β r m * rim D.k L +
      endpointMean D hβ r (translate (Pi.single D.k (s-r-1)) μ) +
      endpointMean D hβ r (translate (Pi.single D.k (s+m+r+1)) μ) := by
  let n := r+m+r
  let t := s-(r:ℤ)-1
  let v := s+(m:ℤ)+r+1
  let Λ := column D.k D.B (t+1) n
  let Ω := column D.k D.B t (n+2)
  have hi : Λ ⊆ Ω := by
    intro x hx
    rw [mem_column_iff D.flat] at hx ⊢
    exact ⟨by omega,by omega,hx.2.2⟩
  have hj : neighborhood Λ ⊆ Ω ∪ wall D.k L (t+1) n := by
    unfold Λ Ω
    rw [hL]
    exact neighborhood_inner _ _ _ _
  let c₀ := (∑ l ∈ Finset.range m, c (s+l)) + m * (12 * |D.β| * rim D.k L)
  let E (i : ℤ) : C(SpinConfiguration N,ℝ) :=
    (endpoint D hβ r).comp ⟨rowAt D.k D.B i,continuous_rowAt _ _ _⟩
  let H : C(SpinConfiguration N,ℝ) := ContinuousMap.const _ c₀ + E t + E v
  have hb := integral_log_le_gate hg hi hj _ H hf (gate_padded_le D hβ U c s m r h hL)
  refine hb.trans_eq ?_
  have hE (i : ℤ) := (E i).continuous.integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  have h₀ := integrable_const (μ := μ.toMeasure) c₀
  have hmean (i : ℤ) : (∫ σ, E i σ ∂μ.toMeasure) =
      endpointMean D hβ r (translate (Pi.single D.k i) μ) :=
    integral_endpoint_row D hβ r i μ
  simp only [H,ContinuousMap.add_apply,ContinuousMap.const_apply]
  rw [integral_add (h₀.fun_add (hE t)) (hE v),integral_add h₀ (hE t),hmean,hmean,
    integral_const,probReal_univ,one_smul,wall_card,Nat.cast_mul]
  unfold c₀ t n v rimFactor rim
  ring

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
