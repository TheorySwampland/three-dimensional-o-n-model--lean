module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Envelope

/-! A simultaneous upper matrix for the random and drift increments of the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

variable {p δ B C ζ e C₀ : ℝ}

theorem AtStop.noise_bound {p : ℝ} (hp : Fitted p) : ∃ C, 0 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop},
    AtStop (P := P) S act → ∀ I : Mark R,
      ∃ M : Record K → Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ,
       (∀ ξ, (M ξ).PosSemidef) ∧
       (∀ ξ, ∀ t ≤ K, Below (∑ k ∈ range t, S.chance.noise k ξ •
         lift Report.final (P.coeff I) Report.table k (held (live act) P.H k ξ)) (M ξ)) ∧
       S.chance.tree.moment (p/2) (fun ξ => norm 4 (M ξ)) ≤
         C * S.chance.tree.moment (p/2) (fun ξ => P.stack I I (S.time ξ) ξ) := by
  obtain ⟨r,hr,he⟩ := hp .both
  change p/2 = _ at he
  obtain ⟨C,hC,h⟩ := Schatten.path_bound r hr (by norm_num : (0:ℝ) < 1/4)
  refine ⟨C,hC,fun {Ω} _ {μ s w K J R P S act} hs I => ?_⟩
  have hk (k : ℕ) (hk : k < K) : S.chance.tree.Known k (held (live act) P.H k) :=
    Schatten.held_known (Schatten.live_known fun j hj => hs.known_act j (hj.trans hk.le))
      (P.known_H k hk)
  have hy (k : ℕ) (ξ : Record K) (x y) :
      held (live act) P.H k ξ x y = held (live act) P.H k ξ y x := by
    by_cases h : live act k ξ
    · rw [Schatten.held_on h,P.H_symm]
    · rw [Schatten.held_off h]
      rfl
  obtain ⟨M,hM,h₁,h₂⟩ := h _ S.chance.tree S.chance.tree_regular K S.chance.noise
    S.chance.is_noise _ (fun k ξ => raise Report.final (P.coeff I) (P.coeff I) Report.table k
      (held (live act) P.H k ξ))
    (fun k h => (hk k h).comp fun X => raise Report.final (P.coeff I) (P.coeff I) Report.table k X)
    (fun k ξ => Schatten.raise_transpose k (hy k ξ))
  refine ⟨M,hM,fun ξ t ht => (h₂ t ht ξ).1,?_⟩
  simp only [hs.stack_eq,← he] at h₁
  exact h₁

theorem increase_bound {p : ℝ} (hp : Fitted p) (hp' : 2 ≤ p) : ∃ Z > 0,
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}
    {δ B ζ e C₀ r : ℝ},
    AtStop (P := P) S act → 0 ≤ r → 0 ≤ e →
    DriftBound S P.Q P.site P.m J P.Λ act p δ B e ζ C₀ → ∀ I : Mark R,
      S.chance.tree.moment (p/2) (fun ξ => P.stack I I (S.time ξ) ξ) ≤ r * (B * I.size^δ)^2 →
      ∃ M : Record K → Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ,
        (∀ ξ, (M ξ).PosSemidef) ∧ (∀ ξ, ∀ t ≤ K, Below (P.increase S act I ξ t) (M ξ)) ∧
        S.chance.tree.moment (p/2) (fun ξ => norm 4 (M ξ)) ≤ Z * (r+e) * (B * I.size^δ)^2 := by
  obtain ⟨C,hC,h⟩ := AtStop.noise_bound hp
  obtain ⟨D,hD,h'⟩ := Schatten.upper_held
  refine ⟨1+C+D,by positivity,fun {Ω} _ {μ s w K J R P S act δ B ζ e C₀ r} hs hr he hd I hi => ?_⟩
  obtain ⟨M,hM,h₁,h₂⟩ := h hs I
  obtain ⟨f,hf,hf',_⟩ := hd (P.F S) (fun j ξ _ => P.F_eq S j ξ) I I
  obtain ⟨N,hN,h₃,h₄⟩ := h' hs.live_iff hf' fun _ _ hk x y => F_symm hk x y
  refine ⟨fun ξ => M ξ + N ξ,fun ξ => (hM ξ).add (hN ξ),fun ξ t ht => ?_,?_⟩
  · simp only [increase,Schatten.lift_add,Schatten.lift_smul,sum_add_distrib]
    exact (h₁ ξ t ht).add (h₄ ξ t ht)
  · let T := S.chance.tree
    have hq : 1 ≤ p/2 := by linarith
    have hq' := zero_lt_one.trans_le hq
    have hn := moment_le (T := T) hq'.le (fun ξ => Schatten.norm_nonneg 4 (N ξ)) h₃
    rw [T.moment_smul hq',abs_of_nonneg hD] at hn
    have h₅ : T.moment (p/2) f ≤ e * (B * I.size^δ)^2 := hf.both.trans_eq (by ring)
    have hm := moment_le (T := T) hq'.le (fun ξ => Schatten.norm_nonneg 4 (M ξ + N ξ))
      (fun ξ => Schatten.norm_add_le (by norm_num) _ _)
    refine (hm.trans (T.moment_add_le hq _ _)).trans
      ((add_le_add (h₂.trans (mul_le_mul_of_nonneg_left hi hC))
        (hn.trans (mul_le_mul_of_nonneg_left h₅ hD))).trans ?_)
    have h₆ : C*r + D*e ≤ (1+C+D)*(r+e) := by nlinarith
    exact (le_of_eq (by ring : C * (r * (B * I.size^δ)^2) + D * (e * (B * I.size^δ)^2) =
      (C*r + D*e) * (B * I.size^δ)^2)).trans (mul_le_mul_of_nonneg_right h₆ (sq_nonneg _))

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
