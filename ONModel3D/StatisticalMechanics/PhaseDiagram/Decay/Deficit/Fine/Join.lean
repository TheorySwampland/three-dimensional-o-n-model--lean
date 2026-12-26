module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Update

/-! Account for the gain in the product of capacities when the two choices of a
label are replaced by a single difference, slow/fine.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

open MeasureTheory Finset Cumulant Function

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq ι]
  {W : Choice ι Ω μ} {H U : Finset ι} {l : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {i : ι} {A a : ℝ}

/-- The difference of the two averages at the chosen layer. -/
def combine (W : Choice ι Ω μ) (l : ℕ) (i : ι) : Ω → ℝ := fun ω =>
  avg W.base.model.move (W.base.kernel l) (W.other i) ω -
    avg W.base.model.move (W.base.kernel l) (W.first i) ω

/-- The estimate on the joined reading with its reduced capacity. -/
def CanJoin (W : Choice ι Ω μ) (l : ℕ) (i : ι) (a : ℝ) : Prop :=
  ∀ U : Finset ι, i ∉ U → (W.view U).Entry l 0 0 l ((W.frame U).point i) a 1 (.single 0 1)
    (fun _ : Unit => W.combine l i)

theorem prod_mass_scale {B : Finset (Finset (Option ι))} (hB : Family B) (hC : C ∈ B)
    (hi : some i ∈ C) (h : ι → ℝ) (a : ℝ) :
    ∏ T ∈ B, mass (update h i (a * h i)) T = a * ∏ T ∈ B, mass h T := by
  rw [← mul_prod_erase _ _ hC, mass_scale hi, ← mul_prod_erase B (mass h) hC, mul_assoc]
  congr 2
  refine prod_congr rfl fun T hT => mass_update ?_ _
  exact fun h' => disjoint_left.mp (hB.disjoint (mem_erase.mp hT).2 hC (mem_erase.mp hT).1) h' hi

variable [Fintype ι]

theorem reset {S : Tower ι Ω μ} {F : Ω → ℝ} {X : Unit → ι → Ω → ℝ}
    (V : S.Valid ∅ X A l 0 0 s D) (hC : C ∈ s.blocks) (hi : some i ∈ C)
    (ha : D.lip i = 1) (hc : D.count i = 1)
    (hF : S.Entry l 0 0 (s.time i) (S.frame.point i) a 1 (.single 0 1) (fun _ : Unit => F)) :
    S.Valid ∅ X (a*A) l 0 0 s (D.set i (fun _ => F) a 1) := by
  refine ⟨V.family, fun k => ?_, ?_, fun u => ?_, fun _ h => absurd h (notMem_empty _),
    fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  · by_cases h : k = i
    · subst k
      simpa only [Dress.set, update_self] using hF
    · simpa only [Dress.set, update_of_ne h] using V.entry k
  · have he : (D.set i (fun _ => F) a 1).count = D.count := by
      change update D.count i 1 = _
      rw [← hc, update_eq_self]
    rw [he]
    exact V.total
  · have he : S.height s (D.set i (fun _ => F) a 1) =
        update (S.height s D) i (a * S.height s D i) := by
      funext k
      by_cases h : k = i
      · subst k
        simp only [Tower.height, Dress.set, update_self, ha, one_mul, mul_assoc]
      · simp only [Tower.height, Dress.set, update_of_ne h]
    rw [he, prod_mass_scale V.family hC hi, mul_left_comm, mul_assoc a A]
    exact mul_le_mul_of_nonneg_left (V.budget u) hF.pos.le

theorem Ready.join (V : W.Ready H A l 0 0 s D) (hi : i ∈ H) (hC : C ∈ s.blocks)
    (hiC : some i ∈ C) (ht : s.time i = l) (hj : W.CanJoin l i a) :
    W.Ready (H.erase i) (a*A) l 0 0 s (D.set i (fun _ => W.combine l i) a 1) := by
  refine ⟨fun U hU => ?_, fun k hk => ?_⟩
  · have hn := notMem_mono hU (notMem_erase i H)
    rw [W.pick_set _ hn]
    obtain ⟨_,ha,hc⟩ := V.single i hi
    exact reset (V.valid U (hU.trans (erase_subset _ _))) hC hiC ha hc (by rw [ht]; exact hj _ hn)
  · obtain ⟨h,hk'⟩ := mem_erase.mp hk
    simpa only [Dress.set, update_of_ne h] using V.single k hk'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice
end
