module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Action
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Column

/-! The marked rectangles provide a common price for the exact operator
correction. Its additive input in the pair case is the current rectangle multiplied by
the negative posterior mean of the shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value scalar Natural turn piece)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {j : Fin K} {ξ : Record K}
  {p δ B C c c' D e : ℝ} {a : Mark R → ℝ}
  {F G : Form ↥(slab s w R)}

theorem Gauge.price {A : ℝ} (hA : 1 ≤ A) :
    ∃ D ≥ 1, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {j : Fin K} {ξ : Record K} {δ C e : ℝ}
      {a : Mark R → ℝ} {v : Ω → ℝ}, Λ.A=A → Layout Λ J ℓ δ →
      Snapshot T Q site m J Λ j ξ δ C a → Walk.Tame μ v → 0 ≤ e →
      T.mean j.val ξ (fun ω => v ω^2) ≤ e^2 →
      Pair.Price (Gauge site m J Λ j a) (T.responses Q j ξ v) J (D * Lift.price Λ * C * e) := by
  obtain ⟨D₁,h₁,t₁⟩ := Gauge.left hA 1 (by decide)
  obtain ⟨D₂,h₂,t₂⟩ := Gauge.left hA 2 (by decide)
  obtain ⟨D₃,h₃,t₃⟩ := Gauge.left hA 3 (by decide)
  let D := 1 + D₁+D₂+D₃
  refine ⟨D,by unfold D; linarith,fun {Ω} _ {μ K m J ℓ R T s w Q site Λ j ξ δ C e a v}
    hΛ hr h hv he he' => ?_⟩
  have hh (d : ℕ) [NeZero d] (hd : d ≤ 3) {F : Form ↥(slab s w R)} {c : ℝ}
      (hF : Natural F) (h₁' : Gauge site m J Λ j a F c) :
      Gauge site m J Λ j a (piece true d (T.responses Q j ξ v) * F) (D * Lift.price Λ * C * e * c) := by
    have hd' := NeZero.pos d
    have hp := Lift.price_pos Λ
    have hC := (h.nonneg none).trans h.unmarked
    have hc := h₁'.1
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
    · refine (t₁ hΛ hr h hv he he' hF h₁').mono h.nonneg ?_
      gcongr; unfold D; linarith
    · refine (t₂ hΛ hr h hv he he' hF h₁').mono h.nonneg ?_
      gcongr; unfold D; linarith
    · refine (t₃ hΛ hr h hv he he' hF h₁').mono h.nonneg ?_
      gcongr; unfold D; linarith
  refine ⟨Gauge.zero,fun h' => h'.mono h.nonneg,fun h' h'' => h'.add h'',fun h' h'' => h'.sub h'',
    fun t _ _ h' => h'.scale t,?_,fun h' => h'.congr⟩
  intro s' d _ hd F c hF h'
  cases s'
  · rw [← Gauge.turn_iff,Pair.turn_mul,Pair.turn_piece,T.turn_responses]
    exact hh d hd hF.turn h'.flip
  · exact hh d hd hF h'

theorem Snapshot.gauge (h : Snapshot T Q site m J Λ j ξ δ C a) :
    Gauge site m J Λ j a (T.pairSeries Q j ξ) 1 := by
  refine ⟨zero_le_one,fun I I' => ?_⟩
  obtain ⟨Z,hZ,_⟩ := h.realize_pair
  let U := Lift.cellRows site m J Λ (I.label s w) j Z
  let V := Lift.cellRows site m J Λ (I'.label s w) j Z
  have he : U * Vᵀ = Lift.block site m J Λ (I.label s w) (I'.label s w) j
      (value (T.pairSeries Q j ξ)) :=
    weighted_product j.val _ _ hZ
  rw [← he,one_mul]
  refine (norm_mul_le (p := 8) (q := 8) (r := 4)
    (by norm_num) (by norm_num) (by norm_num) U Vᵀ).trans ?_
  rw [Schatten.norm_transpose (by norm_num)]
  exact mul_le_mul (h.column hZ I) (h.column hZ I') (norm_nonneg _ _) (h.nonneg I)

theorem scalar_extra (θ σ : ℝ) (F G : Form ↥(slab s w R)) :
    Pair.value (Pair.residual θ F G (scalar (-σ) * G)) =
      fun a b => Pair.extra Table.Partition.Pure θ σ (F a b) (G a b) univ := by
  funext x y
  have he : Pair.residual θ F G (scalar (-σ) * G) x y =
      Pair.extra Table.Partition.Pure θ σ (F x y) (G x y) := by
    simp only [Pair.residual,Pair.correction,Pair.extra,Pair.flux,Ladder.driftOf,Ladder.noiseOf,
      Pi.mul_apply,Pair.scalar,map_neg,map_mul]
    ring
  rw [value,he]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
