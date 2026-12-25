module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Growth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Norm

/-! The exponential of one low order. When one matrix acts in all slots, the table is
the derivative table of `exp (-(D : z^r)/r!)`, bounded by the symmetric powers; one marked
slot is written apart. slow/stitch.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (joint removal)
open _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric (layerAt IsSymmetric OpBound)

variable {J V Ω : Type} [DecidableEq J]

/-- The difference of the cumulants of two states in one order. -/
def lay (E E₀ : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (r : ℕ) : Family J V :=
  fun A y => if #A = r then joint E₀ Q y - joint E Q y else 0

/-- The difference of the cumulants of two states. -/
def gap (E E₀ : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) {I : Type} [Fintype I] [DecidableEq I]
    (y : I → V) : ℝ := joint E Q y - joint E₀ Q y

variable (E E₀ : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ)

theorem gap_equiv {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Nonempty I'] (e : I' ≃ I) (y : I → V) : gap E E₀ Q (y ∘ e) = gap E E₀ Q y := by
  rw [gap, gap, joint_equiv, joint_equiv]

variable [Fintype V]

theorem act_symmetric {r : ℕ} (H : V → V → ℝ) {T : (Fin r → V) → ℝ} (h : IsSymmetric T) :
    IsSymmetric (act (fun _ => H) T) := fun π y =>
  act_relabel π (fun _ => H) (fun z => h π z) y

omit [Fintype V] in
theorem gap_symmetric {r : ℕ} (hr : 1 ≤ r) : IsSymmetric (gap E E₀ Q : (Fin r → V) → ℝ) :=
  fun π y => by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact gap_equiv E E₀ Q π y

/-- The exponential of one order as a derivative table. -/
theorem lay_exp {r : ℕ} (hr : 1 ≤ r) {M : J → V → V → ℝ} {H : V → V → ℝ} {B : Finset J}
    (hM : ∀ i ∈ B, M i = H) (y : {i // i ∈ B} → V) :
    ((lay E E₀ Q r).act M).exp B y =
      removal (layerAt r (act (fun _ => H) (gap E E₀ Q)) y) univ := by
  have k := congrArg (fun F : Series {i // i ∈ B} ℝ => F univ)
    (pull_expo (block B) (((lay E E₀ Q r).act M).at y))
  simp only [pull, map_block] at k
  refine k.trans (expo_congr (l := fun C => -layerAt r (act (fun _ => H) (gap E E₀ Q)) y C)
    fun C _ hC => ?_)
  have sub : C.map (block B) ⊆ B := fun i hi => by
    obtain ⟨j, _, rfl⟩ := mem_map.1 hi; exact j.2
  refine (Family.at_apply _ y sub).trans ?_
  rw [Family.act]
  by_cases h : #C = r
  · have hc : #(C.map (block B)) = r := by rw [card_map, h]
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    let e : Fin r ≃ {i // i ∈ C.map (block B)} :=
      (C.equivFinOfCardEq h).symm.trans
      (Equiv.ofBijective (fun c : {j // j ∈ C} => ⟨block B c.1, mem_map_of_mem _ c.2⟩)
        ⟨fun c c' q => Subtype.ext ((block B).injective (Subtype.mk.inj q)), fun i => by
          obtain ⟨j, hj, q⟩ := mem_map.1 i.2
          exact ⟨⟨j, hj⟩, Subtype.ext q⟩⟩)
    have t : lay E E₀ Q r (C.map (block B)) = fun z => -gap E E₀ Q z := by
      ext z; rw [lay, ite_eq_left hc, gap, neg_sub]
    have u : (fun i : {i // i ∈ C.map (block B)} => M i) = fun _ => H :=
      funext fun i => hM _ (sub i.2)
    rw [t, u, layerAt, dite_eq_left h, ← act_relabel e (fun _ => H)
      (T' := fun z => -gap E E₀ Q z) fun z => by rw [gap_equiv E E₀ Q e z]]
    simp only [act, mul_neg, sum_neg_distrib]
    rfl
  · have t : lay E E₀ Q r (C.map (block B)) = fun _ => 0 := by
      ext z; rw [lay, ite_eq_right (by rwa [card_map])]
    rw [t, layerAt, dite_eq_right h]
    simp [act]

theorem mass_exp_empty (K : Family J V) : K.exp.mass ∅ = 1 := by
  have : IsEmpty {i : J // i ∈ (∅ : Finset J)} := ⟨fun i => notMem_empty i.1 i.2⟩
  simp [Family.mass, Family.exp, expo_empty, size]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
