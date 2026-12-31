module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Root

/-! Every connected set meeting a prescribed set of anchors is
attached to them. Account separately for the empty attachment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {I X : Type} {G : Gas I} {S : Finset I}
    {U : I → Finset X} {N : X → Finset X}
    {d rank : I → ℕ} {a : I → ℂ} {B : ℝ}

open Shield.Frontier.Letter (Attached Anchored)
variable {w : I → ℝ} {R t : Finset I}

theorem anchored (ht : t ∈ pieces G S) (hr : ∃ i ∈ t, i ∈ R) :
    Attached (G.contact S) R t := by
  obtain ⟨hs,hc⟩ := mem_filter.mp ht
  obtain ⟨i,hi,hr⟩ := hr
  intro u hu hn
  by_cases he : i ∈ u
  · exact ⟨i,he,Or.inl hr⟩
  by_contra h
  apply hc.2 u (t \ u) hn ⟨i,mem_sdiff.mpr ⟨hi,he⟩⟩ (union_sdiff_of_subset hu).symm
  intro j hj k hk hjk
  exact h ⟨j,hj,.inr ⟨k,(mem_sdiff.mp hk).1,(mem_sdiff.mp hk).2,
    mem_filter.mpr ⟨mem_powerset.mp hs (hu hj),G.symm hjk⟩⟩⟩

def componentCost (w : I → ℝ) (d : I → ℕ) (t : Finset I) :=
  (∏ i ∈ t, w i) * exp ((∑ i ∈ t, d i : ℕ) : ℝ)

theorem anchored_price (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) (hB' : B ≤ 1)
    (ha : Anchored S R (G.contact S) w d B B) :
    ∑ t ∈ pieces G S with ∃ i ∈ t, i ∈ R, componentCost w d t ≤ 2*B := by
  let T := (pieces G S).filter fun t => ∃ i ∈ t, i ∈ R
  have hn : ∅ ∉ T := by simp [T]
  have hs : insert ∅ T ⊆ S.powerset.filter (Attached (G.contact S) R) := by
    refine insert_subset ?_ ?_
    · refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩
      exact fun _ he hu => (not_nonempty_empty (hu.mono he)).elim
    intro t ht
    obtain ⟨ht,hr⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,anchored ht hr⟩
  have hp (t : Finset I) : 0 ≤ componentCost w d t :=
    mul_nonneg (prod_nonneg fun i _ => hw i) (Real.exp_pos _).le
  have he : ∑ t ∈ insert ∅ T, componentCost w d t ≤ exp B :=
    (sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => hp t)).trans (ha.price hw)
  rw [sum_insert hn,show componentCost w d ∅ = 1 by simp [componentCost],add_comm] at he
  have hl := Real.abs_exp_sub_one_le (show |B| ≤ 1 by rwa [abs_of_nonneg hB])
  rw [abs_of_nonneg hB] at hl
  exact (le_sub_iff_add_le.mpr he).trans ((le_abs_self _).trans hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
