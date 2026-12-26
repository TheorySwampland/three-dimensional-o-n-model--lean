module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Bound

/-! The final scalar noise increment is charged using its fixed-geometry exceptional-step bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Ladder Endpoint
open Walk (Entry)
open Ladder.Insert (Scale)
open Report (Record Known)
open Joint (Mark)
open Joint.Control (sheet width width_pos)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w p δ b u : ℝ}
  {Λ : Scale ↥(slab s w R)} {B : One.Column S ↥(slab s w R)} {ξ : Record K}

variable {τ C D E z σ : ℝ} {ℓ : ℕ} {v : ℝ} {hp : 0 < p} {hu : 0 < u}

theorem pulse_last {V : Type} [Fintype V] {B : One.Column S V}
    (hF : B.F = fun _ => 1) (c : Cell J K V → ℝ) (k : Fin K) (hk : S.time ξ = k.val+1) :
    B.pulse c ξ ^2 = prior T B.Q c k.val ξ + ‖B.noise c k ξ‖^2 := by
  rw [← prior_stop c hF,hk,prior,prior,show
    (univ.filter fun i : Fin K => i.val < k.val + 1) =
      insert k (univ.filter fun i : Fin K => i.val < k.val) by
      ext i
      simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
      omega,Finset.sum_insert (by simp),raw_eq c hF (show k.val < S.time ξ by omega),add_comm]

theorem Checked.pulse_le (h : Checked B m J Λ δ u) (hF : B.F = fun _ => 1)
    (hu : 0 < u) (U : Mark R) (ξ : Record K)
    (hlast : ∀ k : Fin K, S.time ξ = k.val+1 → ‖B.noise (weight B.site m J Λ U) k ξ‖^2 ≤
      6*(u * width δ U)^2) :
    B.pulse (weight B.site m J Λ U) ξ ≤ 3*u*width δ U := by
  let c := weight B.site m J Λ U
  have h₀ := width_pos δ U
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  by_cases hξ : S.time ξ = 0
  · rw [← prior_stop c hF,hξ,prior]
    simp [sq_nonneg]
  let k : Fin K := ⟨S.time ξ - 1,by have := S.le ξ; omega⟩
  have hk : S.time ξ = k.val+1 := by dsimp only [k]; omega
  have hl : k.val < S.time ξ := by omega
  have ha := (h ξ _ hl k.isLt U).2
  rw [pulse_last hF c k hk]
  refine (add_le_add ha.le (hlast k hk)).trans ?_
  nlinarith [sq_nonneg (u * width δ U)]

variable {ι : Type} {P : One.Panel B.site m J Λ ι}

theorem Bound.pulse_bound (h : Bound B m J Λ p δ b u)
    (hg : ∀ k ξ, B.γ k ξ ^ 2 ≤ 1/m) (U : Mark R)
    (he : B.Exceptional P (fun _ => u * width δ U))
    (hl : ∀ ξ, B.lowPart (weight B.site m J Λ U) ξ ≤ (u * width δ U)^2) :
    Joint.One S.chance.tree p δ b (3*u) U (B.pulse (weight B.site m J Λ U)) := by
  obtain ⟨D,hD,h₀⟩ := he
  have hu := h.positive
  have hi := U.size_pos
  refine ⟨fun _ => Real.sqrt_nonneg _,fun ξ =>
    h.checked.pulse_le h.constant hu U ξ fun k _ => ?_,?_⟩
  · have he₀ : 0 ≤ One.Column.edgePrice J Λ m D := One.Column.edgePrice_nonneg
    have he₁ : 0 ≤ (P.edge.card:ℝ) * One.Column.edgePrice J Λ m D := by positivity
    have he₂ := B.edge_le (Λ := Λ) (trim (U.label s w)) hg hD {k} ξ
    rw [sum_singleton,card_singleton,Nat.cast_one,one_mul] at he₂
    unfold weight at hl
    linarith only [he₂,he₁,h₀ ξ,hl ξ,sq_nonneg (u * width δ U)]
  · exact (h.pulse U).trans (by
      have hb : 0 ≤ u*b*U.size^δ :=
        (S.chance.tree.moment_nonneg _ _).trans (h.pulse U)
      linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
