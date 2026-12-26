module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Band
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Mark

/-! The gain on the old slots in terms of the marks of the common stop. See
positive/insert.md (2), (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Matrix Finset Schatten Ladder

variable {s w : ℝ} {R J ℓ : ℕ} {Λ : Insert.Scale ↥(slab s w R)}

/-- A label at any valid dyadic level. -/
def Joint.Tag.atLevel {k c : ℕ} (hk : 2^k ≤ R+1) (hc : c < 2^k) : Joint.Tag R :=
  ⟨⟨k,Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hk)⟩,⟨c,hc⟩⟩

theorem Joint.Tag.region_atLevel (hT : Λ.T = R) (hh : ∀ x, Λ.height x = (x.val 0).toNat)
    {k c : ℕ} (hk : 2^k ≤ R+1) (hc : c < 2^k) :
    (Joint.Tag.atLevel hk hc).region s w = Lift.zone Λ k c := by
  ext x
  rw [Joint.Tag.mem_region]
  change Insert.dyadic R k (x.val 0).toNat = c ↔ Insert.dyadic Λ.T k (Λ.height x) = c
  rw [hT,hh]

/-- A weak bound on the relevant side at every first-slot label suffices to pay for all
of its old-slot windows. -/
theorem Ladder.Lift.MarkedRows.of_marks {X C : Type} [Fintype X] [DecidableEq X] [Fintype C]
    [DecidableEq C] {Y : Option (Set ↥(slab s w R)) → Matrix X C ℝ}
    (hY : Lift.MarkedRows Y) (hr : Lift.RankPlan Λ J ℓ) (hT : Λ.T = R)
    (hh : ∀ x, Λ.height x = (x.val 0).toNat) {θ η e : ℝ}
    (hθ : 0 ≤ θ) (he : e ≤ Λ.A/2 * θ)
    (h : ∀ I : Joint.Mark R, norm 4 (Y (I.label s w)) ≤ η * I.size^θ) :
    Lift.Bands Λ ℓ Y (2 * 4^θ * η) e := by
  refine hY.bands hr hθ he ?_ (fun k hk c hc => ?_)
  · have h₁ : norm 4 (Y none) ≤ η * 1^θ := h none
    simpa only [Real.one_rpow,mul_one] using h₁
  · rw [hT] at hk
    rw [← Joint.Tag.region_atLevel hT hh hk hc]
    exact h (some (Joint.Tag.atLevel hk hc))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
