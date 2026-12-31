module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Embed

/-! Transfer the response to a sum of the elementary probes
simultaneously. The terminal constraint applies at the last index
of the odd solve, which may precede the coarsest level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

open Reference.Boundary
open Response (Normalized)
open Locality (conjugate reweight)

variable {m : ℕ} {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {D : Chain ℝ V E} {ρ C δ : ℝ}
    {J : E 0 →L[ℝ] V 0} {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

variable {N : ℕ} {u ε A K : ℝ} {W : ℕ → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {y : ∀ i, V i} {z : ∀ i, W i} {T : ∀ i, W i →L[ℝ] W (i+1)}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : F →L[ℝ] W 0}

open Critical
variable {n : ℕ} {I : Type}
    {p : Seminorm ℝ (SpinTest 2)} {t : Fin n → Fin n → ℝ} {H R : ℝ}

namespace Location

variable (q : Location D J L ρ C δ I p t H K) (c : Controller D J L ρ C δ)

theorem solution (f : SpinTest 2) :
    Normalized D J L (∑ j, q.Y j f) (c.b (∑ j, q.Y j f)) (c.w (∑ j, q.Y j f)) := by
  refine c.solution _ fun i => ?_
  rw [Finset.sum_apply,Finset.sum_apply,map_sum]
  exact sum_congr rfl fun j _ => q.transfer j f i

theorem direction (S : Sector L J U T u) (hn : m ≤ N)
    (hu : 0 ≤ u) (hρ : 0 ≤ ρ)
    (hr : Response.price C δ * K ≤ R * ε) (ha : Response.price C δ * K ≤ A * ε)
    {f : SpinTest 2} (hf : p f ≤ 1)
    (hz : ∀ i ≤ m, S.extend N (∑ j, q.Y j f) i = z i) :
    ‖S.includeInput (q.input c (u^N) f)‖ ≤ R * size ε u N 0 ∧
    ∃ v : ∀ i, W i,
      U (S.includeInput (q.input c (u^N) f)) = v 0 ∧
      (∀ i < m, v (i+1) = T i (v i)) ∧
      ∀ i ≤ m, ‖v i - z i‖ ≤ A * size ε u N i * ρ^i := by
  have hs := q.solution c f
  exact ⟨S.input_bound c hu (q.total f hf) q.odd.price hr N,_,S.initial N hs,
    S.step N hs hn,S.tangent_bound c hu hρ (q.total f hf) q.odd.price ha hz⟩

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
