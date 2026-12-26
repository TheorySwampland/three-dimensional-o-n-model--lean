module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Charge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Price

/-! The terminal projection pays only the order of the segment. On that order one may
forget the endpoints when estimating the reading from above. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Ladder Endpoint
open Walk (Entry)
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m r : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V]
  {B : One.Column S V}

omit [Fintype V] in
theorem alive_le (site : Fin K → V) (x : Fin r → V) (t : ℕ) : alive site m x t ≤ 1 :=
  prod_le_one₀ (fun a _ => life_nonneg (x a) t) fun a _ => life_le_one (x a) t

theorem projection (B : One.Column S V) (m J : ℕ) (Λ : Scale V) (U : Option (Set V))
    (D : Set (Entry V)) (hr : r ≤ J) (hD : ∀ x ∈ D, x.1 = r)
    {j t : ℕ} (hj : j ≤ t) (ht : t ≤ K) (ξ : Record K) :
    ‖Report.trim (One.rear K J D t) (B.path (One.weight B.site m J Λ U) j ξ)‖ ^ 2 ≤
      ∑ x : Fin r → V, if (⟨r,x⟩ : Entry V) ∈ D ∧ Marked U x then
        square Λ.A Λ.L Λ.T Λ.height Λ.v x * B.read j ξ ⟨r,x⟩ ^ 2 else 0 := by
  let c := One.weight B.site m J Λ U
  have h₁ : ‖Report.trim (One.rear K J D t) (B.path c j ξ)‖ ^ 2 =
      ∑ a, if a ∈ One.rear K J D t then
        (c a * B.read j ξ (Report.table a)) ^ 2 else 0 := by
    rw [Report.norm_trim]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · change (c a * B.read (min j (Report.final a)) ξ (Report.table a)) ^ 2 = _
      rw [min_eq_left (hj.trans ha.2)]
    · rfl
  rw [h₁,Fintype.sum_sigma,sum_eq_single_of_mem ⟨r,Nat.lt_succ_of_le hr⟩ (mem_univ _)]
  · rw [Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => ?_
    refine le_trans (le_of_eq (One.sum_weight B.site m J Λ U D (B.read j ξ) ht
      ⟨r,Nat.lt_succ_of_le hr⟩ x)) ?_
    dsimp only
    split_ifs with hx
    · exact mul_le_of_le_one_right (mul_nonneg (square_nonneg Λ.v_pos _) (sq_nonneg _))
        (alive_le _ _ _)
    · exact le_rfl
  · intro s _ hs
    refine sum_eq_zero fun a _ => ite_eq_right fun ha => hs ?_
    exact Fin.ext (hD _ ha.1)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
