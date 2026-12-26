module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Model
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Result

/-! The shifted transfer window is bounded in the original energy. Its multiplicity is the natural count for the exponential series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set Filter

variable {N d L : ℕ+} {β ρ c lead : ℝ} {R : Action N d} {p : Option Momentum}
variable {u v A M ε : ℝ}

def levels (ρ c : ℝ) (L : ℕ+) (u v : ℝ) : Set ℝ :=
  {E : ℝ | L.val * E - shift ρ c L ∈ Ioo u v}

theorem levels_bounded (ρ c : ℝ) (L : ℕ+) (u v : ℝ) :
    BddAbove (levels ρ c L u v) := by
  refine ⟨(v + shift ρ c L) / L.val, ?_⟩
  intro E hE
  rw [le_div_iff₀ (Nat.cast_pos.mpr L.pos), mul_comm]
  exact (sub_lt_iff_lt_add.mp hE.2).le

theorem actual_counts {r : ℕ} (h : TraceEstimate β ρ lead c L R p r ε) (u v : ℝ) :
    Module.Finite ℂ (copies β lead L R p (levels ρ c L u v)) ∧
      (actual β ρ lead c L R p).Counts (Real.exp (-v)) (Real.exp (-u))
        (Module.finrank ℂ (copies β lead L R p (levels ρ c L u v))) := by
  obtain ⟨hf,he⟩ := Copy.window h (levels_bounded ρ c L u v)
  refine ⟨hf, Series.counts_of_iff (s := actual β ρ lead c L R p)
    (P := fun E => E ∈ levels ρ c L u v) ?_ he⟩
  exact fun E => exp_window (x := L.val * E - shift ρ c L) (u := u) (v := v)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
