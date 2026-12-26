module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Control

/-! Application of the row estimate on a single selected group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

open Schatten (JumpTerrace)

variable {p δ B X ζ C₀ β ρ : ℝ} {b : Mode} {I I' : Mark R}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Pay the jump from a uniform suborder estimate along the live segment. -/
theorem jumps {A : ℝ} (hA : 1 ≤ A) : ∃ D > 0,
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}
    {p δ B C β ρ : ℝ} {I : Mark R} {r ℓ i₀ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y],
      AtStop (P := P) S act → P.Λ.A = A → Layout P.Λ J ℓ δ → 1 ≤ p → 1 ≤ B → 0 ≤ C → 0 ≤ ρ →
      Majorants S P.Q P.site P.m J P.Λ p δ B C →
      (2:ℝ)^i₀ * (D * (r:ℝ)^3 * Lift.price P.Λ * ρ * (1+C)^4) ≤ 1 →
      ∀ U : Segment P act I β Y, (∀ k : Fin K, ∀ ξ, k.val < S.time ξ →
        U.start ≤ k.val → k.val ≤ U.stop →
        Suborder P.site P.m P.Λ.v k (I.label s w) U.row r (P.G k ξ) ρ (I.size^δ)) →
      ∀ I', ∃ j, U.Steps I' j ∧ Two S.chance.tree p δ B 1 I I' (fun ξ => (2:ℝ)^i₀ * √(j ξ^2)) := by
  obtain ⟨D,hD,h⟩ := jump_price hA
  refine ⟨D,hD,fun {Ω} _ {μ s w K J R P S act p δ B C β ρ I r ℓ i₀ Y} _ _
    hs hA hl hp hB hC hρ hm hc U hu I' => ?_⟩
  obtain ⟨j,hj,h₁⟩ := h hA hl hp hB hC P.tame hm I I' U.row r ρ hρ
  refine ⟨j,fun k hk ξ ha h₂ h₃ => ?_,?_⟩
  · have ht := (hs.live_iff k hk ξ).mpr ha
    rw [H,dite_eq_left hk]
    intro n _ X
    exact h₁ ⟨k,hk⟩ ξ ht (hu ⟨k,hk⟩ ξ ht h₂ h₃) X
  · simp only [Real.sqrt_sq (hj.nonneg _)]
    exact (hj.scale (zero_lt_one.trans_le hp) (by positivity)).mono (zero_le_one.trans hB) hc

theorem selected_le (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀)
    (hq : 2 ≤ b.order p) :
    ∃ Z > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}
    {δ B X β : ℝ} {I I' : Mark R} {i₀ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y],
      P.Controlled S act p δ B ζ C₀ X b → 0 < β → (2:ℝ)^i₀ * √β ≤ I.size^δ →
      ∀ (U : Segment P act I β Y) (j : Record K → ℝ), U.Steps I' j →
      Two S.chance.tree p δ B 1 I I' (fun ξ => (2:ℝ)^i₀ * √(j ξ^2)) →
      S.chance.tree.moment (b.order p) (fun ξ => norm 4 (U.noise I' ξ)) ≤
        Z * ((2:ℝ)^i₀)^(-(ζ/8000)) * (X * b.size δ B I I') := by
  obtain ⟨Z,hZ,h⟩ := JumpTerrace.moment_le hζ hζ' hC hq
  refine ⟨Z,hZ,fun {Ω} _ {μ s w K J R P S act δ B X β I I' i₀ Y} _ _ hb hβ hw U j hj hj' => ?_⟩
  obtain ⟨M,hM,h₁,h₂⟩ := hb.column I'
  obtain ⟨r,_,hr,h₃⟩ := hb.frame I I'
  obtain ⟨d,h₄,hd⟩ := hb.divided I I'
  let L := U.terrace hb.stop I' i₀ M r d j hM h₁ hr hd hj
  have h₅ := hb.projected U.proj I'
  have h₆ := hb.with_row (by positivity) hw h₂
  have h₇ : √β ≤ I.size^δ :=
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))).trans hw
  have h₈ := hb.with_row (Real.sqrt_nonneg _) h₇ (hb.loss I')
  have h₉ := b.of_two (hj'.mono (zero_le_one.trans hb.hB) hb.hX)
  refine h L hβ P.H_symm _ (mul_nonneg (zero_le_one.trans hb.hX)
    (b.size_pos (zero_lt_one.trans_le hb.hB) _ _ _).le)
    h₅.1 h₅.2 h₃ h₆ ?_ (b.of_two h₄) h₉
  change S.chance.tree.moment _ (fun ξ => √β * √(norm 4 (∑ k ∈ range K,
    lift Report.final (P.coeff I') Report.table k (held (live act) P.loss k ξ)))) ≤ _
  simp only [hb.stop.waste_eq]
  exact h₈

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
