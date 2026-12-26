module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Major
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Band
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Envelope

/-! From the provisional diagonal bounds to a common scalar price on each side.
The same pair of prices controls every current rectangle before the stop.
See positive/insert.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Matrix Finset Schatten Endpoint Ladder
open Report (Record)

/-- Passing from the projections used in `halted_bound` to those used by the strict live
indicator in a step. -/
theorem majorants_of_cut : ∃ A > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    {T : Walk μ K} {s w : ℝ} {R : ℕ} (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ)
    (site : Fin K → ↥(slab s w R)) (m J : ℕ) (Λ : Insert.Scale ↥(slab s w R)) {p δ B C : ℝ},
    0 < p → (∀ I : Mark R, ∃ D : Record K → Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ,
      (∀ ξ, (D ξ).PosSemidef) ∧
      (∀ ξ, ∀ j : Fin K, j.val < S.time ξ → Below (cut Report.final j (frozen Report.final
        (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v (I.label s w)) Report.table
        (fun k => T.pairTable Q k ξ) j)) (D ξ)) ∧
      One S.chance.tree p δ B C I (fun ξ => √(norm 4 (D ξ)))) →
    Majorants S Q site m J Λ p δ B (A*C) := by
  obtain ⟨A,hA,h⟩ := active_of_cut
  refine ⟨A,hA,fun {Ω} _ {μ K T s w R} S Q site m J Λ {p δ B C} hp hd I => ?_⟩
  obtain ⟨D,hD,h₁,h₂⟩ := hd I
  choose E hE h₃ h₄ using fun ξ => h Report.final
    (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v (I.label s w)) Report.table
    (fun k => T.pairTable Q k ξ) K (S.time ξ) (fun a => Nat.le_of_lt_succ a.2.2.isLt) (D ξ) (hD ξ) (h₁ ξ)
  exact ⟨E,hE,h₄,(h₂.scale hp hA.le).le hp.le (fun _ => Real.sqrt_nonneg _) h₃⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}
  {s w : ℝ} {R : ℕ} {S : Low.Stop T} {Q : ↥(slab s w R) → Ω → ℝ}
  {site : Fin K → ↥(slab s w R)} {m J : ℕ} {Λ : Insert.Scale ↥(slab s w R)} {p δ B C : ℝ}

/-- The current rectangle with the indicator of a live observation. -/
def current (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ) (site : Fin K → ↥(slab s w R))
    (m J : ℕ) (Λ : Insert.Scale ↥(slab s w R)) (I I' : Option (Set ↥(slab s w R)))
    (ξ : Record K) (j : Fin K) :=
  Lift.block site m J Λ I I' j (if j.val < S.time ξ then T.pairTable Q j.val ξ else 0)

theorem Majorants.current_cover (h : Majorants S Q site m J Λ p δ B C)
    (hQ : ∀ x, Walk.Tame μ (Q x)) :
    ∃ a : Mark R → Record K → ℝ, (∀ I, One S.chance.tree p δ B C I (a I)) ∧
      ∀ I I' : Mark R, ∀ ξ, Lift.Cover (current S Q site m J Λ (I.label s w) (I'.label s w) ξ)
        (a I ξ * a I' ξ) := by
  choose D hD h₁ h₂ using h
  refine ⟨fun I ξ => √(norm 4 (D I ξ)),h₂,fun I I' ξ => ?_⟩
  exact cover_raise (F := fun j : Fin K => T.pairTable Q j.val ξ) (fun j _ => T.kernel_pair hQ _ _)
    (hD I ξ) (hD I' ξ) (h₁ I ξ) (h₁ I' ξ)

theorem marked_current (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ) (site : Fin K → ↥(slab s w R))
    (m J : ℕ) (Λ : Insert.Scale ↥(slab s w R)) (I' : Option (Set ↥(slab s w R)))
    (ξ : Record K) (j : Fin K) :
    Lift.MarkedRows fun I => current S Q site m J Λ I I' ξ j := by
  simp only [current,Lift.block_eq]
  exact Lift.marked_cellRows _ _ _ _ _ _

theorem current_bands {ℓ : ℕ} (hr : Lift.RankPlan Λ J ℓ) (hT : Λ.T = R)
    (hh : ∀ x, Λ.height x = (x.val 0).toNat) (hδ : 0 ≤ δ)
    {e : ℝ} (he : e ≤ Λ.A/2 * (δ/2))
    {a : Mark R → Record K → ℝ} (ha : ∀ I, One S.chance.tree p δ B C I (a I))
    (h : ∀ I I' : Mark R, ∀ ξ, Lift.Cover (current S Q site m J Λ (I.label s w) (I'.label s w) ξ)
      (a I ξ * a I' ξ)) (I' : Mark R) (ξ : Record K) (j : Fin K) :
    Lift.Bands Λ ℓ (fun I => current S Q site m J Λ I (I'.label s w) ξ j)
      (2 * 4^(δ/2) * (C * a I' ξ)) e := by
  refine (marked_current _ _ _ _ _ _ _ _ _).of_marks hr hT hh (by positivity) he fun I => ?_
  exact ((h I I' ξ).norm_le j).trans
    ((mul_le_mul_of_nonneg_right ((ha I).weak ξ) ((ha I').nonneg ξ)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
