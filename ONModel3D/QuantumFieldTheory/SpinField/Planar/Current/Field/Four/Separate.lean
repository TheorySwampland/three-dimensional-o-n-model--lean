module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Word
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Grid

/-! A bound on separated double charges passes to a bound on separated
physical time marks. The volume threshold may depend on the finite
window, and all orderings use the same underlying field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open Filter NonGaussian StatisticalMechanics
open PhaseDiagram.Threshold (Side project)
open scoped Classical Topology

variable {B : Finset Site} {l : ℕ} {h Q : ℝ}

def Spaced (l : ℕ) (M : Multiset Site) : Prop :=
  M.Nodup ∧ ∀ x ∈ M, ∀ y ∈ M, x ≠ y → (l:ℝ) ≤ dist x y

def ChargeBound (h : ℝ) (B : Finset Site) (l : ℕ) (Q : ℝ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
    Spaced l {a,b,c,d} → fourCharge h a b c d ≤ Q

theorem spaced_tuple (hl : 0 < l) {x : Fin 4 → B} (hx : NearLeg.separated l x) :
    Spaced l {(x 0).val,(x 1).val,(x 2).val,(x 3).val} := by
  have hi : Function.Injective (fun i => (x i).val) := by
    intro i j h
    by_contra hn
    have hd : (l:ℝ) ≤ dist (x i).val (x j).val := hx hn
    rw [show (x i).val = (x j).val from h,dist_self] at hd
    exact (Nat.cast_pos.mpr hl : 0 < (l:ℝ)).not_ge hd
  have hb (z : Site) (hz : z ∈ ({(x 0).val,(x 1).val,(x 2).val,(x 3).val} : Multiset Site)) :
      ∃ i, z = (x i).val := by
    simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  constructor
  · simp only [Multiset.insert_eq_cons,Multiset.nodup_cons,Multiset.mem_cons,
      Multiset.mem_singleton,Multiset.nodup_singleton]
    refine ⟨?_,?_,?_,trivial⟩
    · rintro (h|h|h) <;> have ht := hi h <;> omega
    · rintro (h|h) <;> have ht := hi h <;> omega
    · intro h; have ht := hi h; omega
  · intro u hu v hv huv
    obtain ⟨i,rfl⟩ := hb u hu
    obtain ⟨j,rfl⟩ := hb v hv
    exact hx (fun h => huv (by rw [h]))

theorem periodic_bound (hh : 0 < h) (hq : ChargeBound h B l Q) (hQ : 0 < Q) :
    ∀ᶠ L : Side in atTop, ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      Spaced l {a,b,c,d} → quartic (rotor L hh.le)
        (project L a) (project L b) (project L c) (project L d) ≤ 2 * Q := by
  refine (eventually_all_finset _).mpr fun a ha => (eventually_all_finset _).mpr fun b hb =>
    (eventually_all_finset _).mpr fun c hc => (eventually_all_finset _).mpr fun d hd => ?_
  by_cases hs : Spaced l {a,b,c,d}
  · have hu := (hq a ha b hb c hc d hd hs).trans_lt (by linarith only [hQ] : Q < 2 * Q)
    filter_upwards [(four_limit hh a b c d).eventually_lt_const hu] with L hL _
    exact hL.le
  exact Eventually.of_forall fun _ h => (hs h).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
