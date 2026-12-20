module

public import ONModel3D.StatisticalMechanics.Directional.Agreement
public import ONModel3D.StatisticalMechanics.Directional.Tail
import ONModel3D.StatisticalMechanics.Directional.Telescope

/-! Change only the endpoints outside the original box, retaining
the common pins inside it. See ising-ii/random.md, lines 110–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {N : ℕ+}

theorem exterior_difference {U B : Finset Site} (hu : U ⊆ B)
    (F : Boundary N → ℝ) (d : Site → ℝ) (hd : ∀ i, 0 ≤ d i) (b b' : Boundary N)
    (hfix : ∀ i ∈ U, ∀ j ∈ B, j ∉ U → b (i,j) = b' (i,j))
    (hc : ∀ v w, Agrees U v w → F v = F w)
    (h : ∀ i ∈ U, ∀ j ∈ outside B i, ∀ v : Boundary N,
      |F (Function.update v (i,j) (b (i,j))) - F (Function.update v (i,j) (b' (i,j)))| ≤ d i) :
    |F b - F b'| ≤ 6 * ∑ i ∈ rim B, d i := by
  let S := U.biUnion fun i => (outside B i).image fun j => (i,j)
  have mem (i j : Site) : (i,j) ∈ S ↔ i ∈ U ∧ j ∈ outside B i := by
    simp [S]
  have he : F (fun e => if e ∈ S then b' e else b e) = F b' := by
    refine hc _ _ fun i hi j hj => ?_
    obtain ⟨ha, hn⟩ := mem_outside.mp hj
    by_cases hb : j ∈ B
    · simp only [mem, mem_outside, hb, not_true_eq_false, and_false, ite_false]
      exact hfix i hi j hb hn
    · exact ite_eq_left ((mem i j).mpr ⟨hi, mem_outside.mpr ⟨ha,hb⟩⟩)
  have ht := telescope S F (fun e => d e.1) b b' (by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := (mem i j).mp hij
    exact h i hi j hj)
  rw [he] at ht
  have hr : ∀ e ∈ S, e.1 ∈ rim B := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := (mem i j).mp hij
    obtain ⟨ha,hn⟩ := mem_outside.mp hj
    exact mem_rim.mpr ⟨hu hi, fun hs => hn (hs ha)⟩
  refine ht.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to' hr d, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hd i)
  have hcard : (S.filter (fun e => e.1 = i)).card ≤ (adjacent i).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro e he
      obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp he
      exact (mem_outside.mp ((mem e.1 e.2).mp hs).2).1
    · intro e he f hf hfg
      exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) hfg
  exact_mod_cast hcard.trans (card_adjacent i)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
