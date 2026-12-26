module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Cell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Group
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Read
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Current

/-! The current marked prices needed at every live observation, including the
charge for a response to an arbitrary extra signal. See onset/jump.md (5) and
positive/insert.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ d R : ℕ} {T : Walk μ K}
  {s w : ℝ} {S : Low.Stop T} {Q : ↥(slab s w R) → Ω → ℝ}
  {site : Fin K → ↥(slab s w R)} {Λ : Scale ↥(slab s w R)} {p δ B C : ℝ}
  {j : Fin K} {ξ : Record K}

/-- The rank and label hypotheses, shared by the steps of the stop. -/
structure Layout {s w : ℝ} {R : ℕ} (Λ : Scale ↥(slab s w R)) (J ℓ : ℕ) (δ : ℝ) : Prop where
  rank : Lift.RankPlan Λ J ℓ
  height : Λ.T = R
  coord : ∀ x, Λ.height x = (x.val 0).toNat
  first : 3 < Λ.L
  last : 3 ≤ J
  positive : 0 < δ
  small : δ ≤ 1/10^5
  reserve : 10^11 ≤ Λ.A * δ

/-- Width of a dyadic mark charged at one step. -/
def diagonalPrice (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ)
    (site : Fin K → ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (j : Fin K) (ξ : Record K) (I : Mark R) :=
  √(norm 4 (lift (n := Cell J K _) Report.final
    (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v (I.label s w)) Report.table j
    (T.pairTable Q j.val ξ)))

/-- A price uniform over live steps. -/
structure Snapshot (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ)
    (site : Fin K → ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (j : Fin K) (ξ : Record K) (δ C : ℝ) (a : Mark R → ℝ) : Prop where
  tame : ∀ x, Walk.Tame μ (Q x)
  mass : T.mass j.val ξ ≠ 0
  weak : ∀ I, a I ≤ C * I.size^(δ/2)
  bound : ∀ I, diagonalPrice T Q site m J Λ j ξ I ≤ a I

theorem Majorants.snapshot (h : Majorants S Q site m J Λ p δ B C)
    (hQ : ∀ x, Walk.Tame μ (Q x)) :
    ∃ a : Mark R → Record K → ℝ, (∀ I, One S.chance.tree p δ B C I (a I)) ∧
      (∀ I I' : Mark R, ∀ ξ, Lift.Cover (current S Q site m J Λ (I.label s w) (I'.label s w) ξ)
        (a I ξ * a I' ξ)) ∧
      ∀ ξ, ∀ j : Fin K, j.val < S.time ξ →
        Snapshot T Q site m J Λ j ξ δ C (fun I => a I ξ) := by
  choose D hD h₁ h₂ using h
  refine ⟨fun I ξ => √(norm 4 (D I ξ)),h₂,fun I I' ξ => ?_,fun ξ j hj =>
    ⟨hQ,(S.good ξ j hj).1,fun I => (h₂ I).weak ξ,fun I => ?_⟩⟩
  · exact cover_raise (F := fun j : Fin K => T.pairTable Q j.val ξ) (fun j _ => T.kernel_pair hQ _ _)
      (hD I ξ) (hD I' ξ) (h₁ I ξ) (h₁ I' ξ)
  · exact Real.sqrt_le_sqrt (norm_mono (by norm_num) (lift_pos (T.kernel_pair hQ _ _) _)
      (h₁ I ξ j hj))

variable {a : Mark R → ℝ}

namespace Snapshot

variable (h : Snapshot T Q site m J Λ j ξ δ C a)

include h

theorem nonneg (I : Mark R) : 0 ≤ a I := (Real.sqrt_nonneg _).trans (h.bound I)

theorem unmarked : a none ≤ C := by
  have h₁ : a none ≤ C * 1^(δ/2) := h.weak none
  simpa only [Real.one_rpow,mul_one] using h₁

theorem tagged [NeZero d] (hr : Layout Λ J ℓ δ) (hd : d ≤ 3) {F : Ω → ℝ} (hF : Walk.Tame μ F)
    {e : ℝ} (he : 0 ≤ e) (he' : T.mean j.val ξ (fun ω => F ω^2) ≤ e^2) (I : Mark R) :
    norm 2 (Insert.oneRow (Lift.tagged site m j (I.label s w) (Pair.atom d (T.responses Q j ξ F)))) ≤
      3*e*a I := by
  have ha := h.nonneg I
  have hv := Λ.v_pos
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [tagged_sq]
  refine (lowMass_response hd hr.first hr.last h.mass h.tame hF he' (h.bound I)).trans ?_
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hv.le hr.rank.small)) _

theorem lowGain [NeZero d] (hr : Layout Λ J ℓ δ) (hd : d ≤ 3) {F : Ω → ℝ} (hF : Walk.Tame μ F)
    {e : ℝ} (he : 0 ≤ e) (he' : T.mean j.val ξ (fun ω => F ω^2) ≤ e^2) (I : Mark R) :
    Lift.LowGain site m Λ j ℓ (I.label s w) (Pair.atom d (T.responses Q j ξ F))
      (2 * 4^(δ/2) * (3*e*C)) (3*e*a I) := by
  have h₁ (z : Fin d → ↥(slab s w R)) (i : Fin d) :
      Pair.atom d (T.responses Q j ξ F) (z ∘ Equiv.swap 0 i) = Pair.atom d (T.responses Q j ξ F) z := by
    rw [Walk.atom_single hd h.mass h.tame hF,Walk.atom_single hd h.mass h.tame hF,T.single_perm]
  have h₂ := hr.positive
  refine Lift.lowGain_of_marks h₁ hr.rank hr.height hr.coord (by omega) (by positivity) ?_
    (fun I' => ?_) I (h.tagged hr hd hF he he' I)
  · have : (d:ℝ) ≤ 3 := by exact_mod_cast hd
    linarith [hr.reserve]
  · exact (h.tagged hr hd hF he he' I').trans
      ((mul_le_mul_of_nonneg_left (h.weak I') (by positivity : 0 ≤ 3*e)).trans_eq (by ring))

end Snapshot

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
