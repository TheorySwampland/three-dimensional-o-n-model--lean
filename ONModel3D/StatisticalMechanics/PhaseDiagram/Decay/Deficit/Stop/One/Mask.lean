module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Grade

/-! Time and order multipliers. In an insertion the output order is fixed by the order of
the old rows and the degree inserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V]
  {Λ : Scale V} {u : ℝ}

/-- Bounded weights, constant on each order at each step. -/
structure Mask (K : ℕ) where
  val : Fin K → ℕ → ℝ
  le : ∀ k r, |val k r| ≤ 1

namespace Mask

variable (z : Mask K)

/-- The order after adding a homogeneous factor. -/
def shift (d : ℕ) : Mask K :=
  ⟨fun k r => z.val k (d+r),fun k r => z.le k (d+r)⟩

/-- Action of a mask on the old table. -/
def act (G : Record K → Fin K → Entry V → Unit → ℝ)
    (ξ : Record K) (k : Fin K) (a : Entry V) (c : Unit) :=
  z.val k a.1 * G ξ k a c

omit [Fintype V] [DecidableEq V] in
theorem symmetric {G : Record K → Fin K → Entry V → Unit → ℝ} {ξ : Record K} {k : Fin K}
    (h : Lift.Symmetric (G ξ k)) : Lift.Symmetric (z.act G ξ k) := by
  intro r π x c
  rw [act,act,h]

omit [Fintype V] [DecidableEq V] in
theorem known {G : Record K → Fin K → Entry V → Unit → ℝ} {k : Fin K}
    (h : S.chance.tree.Known k.val fun ξ => G ξ k) :
    S.chance.tree.Known k.val fun ξ => z.act G ξ k := by
  intro ξ η he
  funext a c
  simp only [act,h ξ η he]

end Mask

namespace Column

variable (B : Column S V)

omit [Fintype V] in
theorem mask_eq (Λ : Scale V) (hu : 0 < u) (I : Option (Set V)) (ξ : Record K)
    (z : Mask K) (k : Fin K) :
    Lift.cellRows B.site m J (atRadius Λ hu) I k (z.act B.input ξ k) =
      vector (fun a => (Λ.v/u)^a.1.val * (z.val k a.1.val * B.current m J Λ I ξ k a ())) := by
  ext a c
  cases c
  change (if k.val < Report.final a then weight B.site m J (atRadius Λ hu) I a *
    (z.val k a.1.val * B.input ξ k (Report.table a) ()) else 0) =
    factor Λ u a * (z.val k a.1.val * (if k.val < Report.final a then
      weight B.site m J Λ I a * B.input ξ k (Report.table a) () else 0))
  rw [radius_weight Λ hu]
  split_ifs <;> ring

theorem mask_cover (hu : 0 < u) (hv : Λ.v/u ≤ 1/2) (I : Option (Set V)) (ξ : Record K)
    {D : Matrix (Cell J K V) (Cell J K V) ℝ}
    (hd : D.PosSemidef)
    (h : ∀ k : Fin K, k.val < S.time ξ → Below
      (Schatten.lift Report.final (weight B.site m J Λ I) Report.table k (T.pairTable B.Q k ξ)) D)
    (z : Mask K) :
    Lift.Cover (fun k : Fin K => Lift.cellRows B.site m J (atRadius Λ hu) I k (z.act B.input ξ k))
      (2 * √(norm 4 D)) := by
  have h₀ := div_nonneg Λ.v_pos.le hu.le
  simp only [B.mask_eq]
  refine grade_cover (fun a : Cell J K V => a.1) (fun i => pow_nonneg h₀ i.val)
    (factor_sum _ h₀ hv) (fun k i => z.val k i.val) (fun k i => z.le _ _) hd
    (B.current m J Λ I ξ) (fun k => ?_)
  by_cases hk : k.val < S.time ξ
  · exact (B.current_below I ξ k hk).trans (h k hk)
  · have hz : B.current m J Λ I ξ k = 0 := by
      ext a c
      simp [current,Lift.cellRows,input,hk]
    rw [hz,Matrix.zero_mul]
    exact below_zero hd

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
