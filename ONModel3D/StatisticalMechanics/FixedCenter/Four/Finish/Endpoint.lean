module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Entropy
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Turn
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Definition

/-! On each later mesh node the rotated snapshot gain is bounded
by the rotated spin gain and the entropy of the actual resampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Finish

open MeasureTheory Four.Stream
open Regime (b C)
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {v a : E → ℝ} {t : ℝ} {n : ℕ}

theorem endpoint (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hd : Fill.Degree G) (hc : Fintype.card E = 3 * Fintype.card V)
    (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e)
    (ha : ∀ e, |a e| ≤ 1) {j : Fin (2*n)} (hj : j ∈ Ito.later n) (θ : ℝ) :
    (∫ ω, G.gain a (Ito.time (b t) n j.val) (now ω j.val)
      ∂(Ready.law G v t n).map (Rotation.world G θ)) ≤
    (∫ ω, Real.log (Tilted.original G a (Rotation.world G θ ω).1.1) ∂Ready.law G v t n) +
      Ready.D G.β * Fintype.card V * t^2 := by
  have hz := (Rotation.world_preserving G θ (2*n) (Ito.size (b t) n)).measurable
  have ho := (Tilted.continuous_original G a).log fun σ => (Tilted.original_pos G a σ).ne'
  have hm : Measurable (fun ω : World N V E (2*n) => Real.log (Tilted.original G a ω.1.1)) :=
    ho.measurable.comp measurable_fst.fst
  rw [← integral_map hz.aemeasurable hm.aestronglyMeasurable]
  exact Slope.reduced_le θ (K := C G.β t ^ 2) (Ready.valid r hv hn) r.window ha
    (Ready.entropy r hv hn hd hc hr) (hn.trans_le (Ito.mem_later.mp hj)) j.isLt.le

theorem after_drop (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hd : Fill.Degree G) (hc : Fintype.card E = 3 * Fintype.card V)
    (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e)
    (ha : ∀ e, |a e| ≤ 1) {j : Fin (2*n)} (hj : j ∈ Ito.later n)
    {H : ℝ} (hdrop : Orbit.drop G a (b t) (Ready.law G v t n) j ≤ H) :
    (∫ ω, G.gain a (Ito.time (b t) n j.val) (now ω j.val) ∂Ready.law G v t n) ≤
    (∫ ω, Real.log (Tilted.original G a (Rotation.world G (Real.pi/2) ω).1.1)
      ∂Ready.law G v t n) + (H + Ready.D G.β * Fintype.card V * t^2) := by
  have he := endpoint r hv hn hd hc hr ha hj (Real.pi/2)
  exact (sub_le_iff_le_add.mp hdrop).trans ((add_le_add_right he H).trans_eq (by ac_rfl))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Finish
end
