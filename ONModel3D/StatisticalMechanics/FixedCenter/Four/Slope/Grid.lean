module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Variation
import Mathlib.Tactic

/-! The radius window remains valid at all earlier positive times. Thus
one compact support controls the gain at every positive mesh node. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope

open MeasureTheory Filter Four.Stream
open Leaf (Side)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b t C K R D B ε s Δ : ℝ}

theorem earlier (w : Difference.Window b K R) (hs : 0 < s) (hs' : s ≤ b) :
    Difference.Window s K R := by
  have hK := w.hK
  have hR := w.hR
  refine ⟨hs,w.hK,w.hR,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' two_pos.le)
      (by positivity)).trans w.hc
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' two_pos.le)
      (by positivity)).trans w.hk
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hs' (by positivity))
    (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_right hs' hK) _) 2)) (by norm_num)).trans w.hz

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {ν : Measure (World N V E m)}

omit [DecidableEq V] in
theorem snapshot_preserving (G : Graph N V E) (hΔ : 0 < Δ) (hk : k ≤ m) :
    MeasurePreserving (Balance.snapshot k) (G.law m Δ) (G.snap (k*Δ)) := by
  have hu : MeasurePreserving (fun W => Mesh.X W k)
      (Mesh.law m (Index E) Δ) (Mesh.step (Index E) (k*Δ)) :=
    ⟨(Mesh.continuous_X k).measurable,Mesh.map_X _ _ hΔ hk⟩
  exact (MeasurePreserving.id G.pool).prod hu

variable [IsFiniteMeasure ν] (w : Difference.Window b K R)
  (G : Graph N V E) (a : E → ℝ) (h : Balance.Support K R ν)

include w h
theorem integrable_gain (hs : 0 < s) (hs' : s ≤ b) (hk : k ≤ m) :
    Integrable (fun ω => G.gain a s (now ω k)) ν :=
  h.integrable w.hR ((Balance.continuous_gain (earlier w hs hs') G a
    (show s ∈ Ito.slab s from ⟨(half_lt_self hs).le,le_rfl⟩)).comp
    (Convert.continuous_now m k).continuousOn (fun _ hω => Balance.snapshot_mem hω hk))

omit [DecidableEq V] [DecidableEq E] in
theorem integrable_original :
    Integrable (fun ω => Real.log (Tilted.original G a ω.1.1)) ν := by
  have ho := (Tilted.continuous_original G a).log fun σ => (Tilted.original_pos G a σ).ne'
  exact h.integrable w.hR (ho.comp continuous_fst.fst).continuousOn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope
end
