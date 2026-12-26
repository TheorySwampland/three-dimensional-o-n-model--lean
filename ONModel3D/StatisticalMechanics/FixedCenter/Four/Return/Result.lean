module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Return.Pointwise
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Return.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange.Pair
import Mathlib.Tactic.Linarith

/-! Return the quarter-turn terminal comparison to the common
original record. The target plane is the second one and the
reference tilt is in the first plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Return

open MeasureTheory Four.Stream
open Five.Exchange (Cost expect)
open Five.Transfer (extra)
open Five.Closure (p)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {v : E → ℝ} {m : ℕ} {Δ C K R D t : ℝ}

theorem replacement (h : Resample.Valid G v m Δ C R) (K : ℝ) (A : Cost N D)
    (net : Five.Network G.u G.v (fun _ => G.β) D) (l : ℕ) (ht : 0 < t) (ht' : t ≤ 1) :
    p * (∫ ω, Real.log (Tilted.original G (fun e => 2^l * v e)
        (Rotation.world G (Real.pi/2) ω).1.1) ∂Resample.law G v m Δ C K R) ≤
    expect G.H (Tilted.original G v)
      (fun σ => A.replacement G.u G.v (fun _ => G.β) v l t
        (fun i => Moderate.planar G.c G.d (σ i))) +
    extra A t * 2 * (∫ z, Reload.count z ∂Resample.joint G v m Δ C K R) := by
  let u := fun e => 2^l * v e
  let F (ω : World N V E m) := Real.log (Tilted.original G u (Rotation.world G (Real.pi/2) ω).1.1)
  have hi : Integrable F (Resample.law G v m Δ C K R) := integrable h K u
  have ho := Resample.Valid.out G v m Δ C K R
  have hj := ho.integrable_comp_of_integrable hi
  obtain ⟨hh,he⟩ := initial_price h K A l t
  have hk := (h.integrable_count K).const_mul (extra A t * 2)
  have hb := integral_mono (hj.const_mul p) (hh.fun_add hk) (pointwise v A net l ht ht')
  rw [integral_const_mul, integral_add hh hk, he, integral_const_mul] at hb
  change p * (∫ ω, F ω ∂Resample.law G v m Δ C K R) ≤ _
  rw [← ho.map_eq, integral_map ho.measurable.aemeasurable
    (by rw [ho.map_eq]; exact hi.aestronglyMeasurable)]
  exact hb

theorem pair (h : Resample.Valid G v m Δ C R) (A : Cost N D)
    (net : Five.Network G.u G.v (fun _ => G.β) D) (l : ℕ) (ht : 0 < t) (ht' : t ≤ 1)
    {B : ℝ} (hB : 4^l * Tilted.gain G v ≤
      (∫ ω, Real.log (Tilted.original G (fun e => 2^l * v e)
        (Rotation.world G (Real.pi/2) ω).1.1) ∂Resample.law G v m Δ C K R) + B) :
    Exchange.Pair A G.u G.v (fun _ => G.β) v l t
      (p * B + extra A t * 2 * (∫ z, Reload.count z ∂Resample.joint G v m Δ C K R))
      G.c G.d G.a G.b := by
  rw [Exchange.Pair, Five.Exchange.same_gain net.strength G.axes.cd G.axes.ab]
  change p * 4^l * Tilted.gain G v ≤ expect G.H (Tilted.original G v)
    (fun σ => A.replacement G.u G.v (fun _ => G.β) v l t
      (fun i => Moderate.planar G.c G.d (σ i))) + _
  linarith only [replacement h K A net l ht ht',
    mul_le_mul_of_nonneg_left hB (zero_lt_one.trans Five.Closure.p_gt).le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Return
end
