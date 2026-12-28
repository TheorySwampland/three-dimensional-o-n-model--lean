module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Product

/-!
# Joint convergence from a difference estimate in the thinnest slot
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter
open scoped Topology

variable {ι U E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [Fintype ι] {f : (ι → ℕ) → U → E} {s : ι → Finset ℝ}

def BoxBound (f : (ι → ℕ) → U → E) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ι → ℕ, (∀ j, n j ≤ k) → ∀ x, ‖f n x‖ ≤ C

def FaceBound (s : ι → Finset ℝ) (f : (ι → ℕ) → U → E) (i : ι) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, Leads i n → (s i).card ≤ n i → ∀ x,
    ‖Summation.applyList (factors i (s i).toList) f n x‖ ≤
      C * ((1 : ℝ) / 2) ^ (n i * Fintype.card ι)

theorem face_bound {a : List ι} (ha : a.Nodup) {i : ι} (hi : i ∈ a)
    (hb : BoxBound f) (hd : FaceBound s f i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, Leads i n → ∀ x,
      ‖Summation.applyList (product s a) f n x‖ ≤
        C * ((1 : ℝ) / 2) ^ (n i * Fintype.card ι) := by
  obtain ⟨A,hA,hf⟩ := hd
  obtain ⟨B,hB,hg⟩ := hb (s i).card
  let V := cost (product s (a.erase i)) * A
  let W := cost (product s a) * B / (((1 : ℝ) / 2) ^ ((s i).card * Fintype.card ι))
  have hV : 0 ≤ V := mul_nonneg (cost_pos _).le hA
  refine ⟨max V W,hV.trans (le_max_left _ _),?_⟩
  intro n hn x
  by_cases hk : (s i).card ≤ n i
  · rw [Summation.applyList_perm (axis_last hi s), Summation.applyList_append]
    exact (norm_face (other_axes hi ha s) hf hn hk x).trans
      (mul_le_mul_of_nonneg_right (le_max_left V W) (by positivity))
  · have hkn : n i ≤ (s i).card := le_of_not_ge hk
    have hn' : ∀ j, n j ≤ (s i).card := fun j => (hn j).trans hkn
    refine (norm_on (product s a) (fun m => ∀ j, m j ≤ (s i).card)
      (fun z _ m hm j => (update_le z.1 m j).trans (hm j)) hg n hn' x).trans ?_
    have hp : ((1 : ℝ) / 2) ^ ((s i).card * Fintype.card ι) ≤
        (1 / 2) ^ (n i * Fintype.card ι) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right _ hkn)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (hV.trans (le_max_left _ W)))
    exact (div_le_iff₀ (by positivity)).mp (le_max_right V W)

theorem uniform_of_faces [Nonempty ι] [CompleteSpace E]
    (hz : ∀ i, 0 ∈ s i) (hs : ∀ i, ∀ d ∈ s i, 0 ≤ d)
    (hb : BoxBound f) (hd : ∀ i, FaceBound s f i) :
    ∃ g, TendstoUniformly f g atTop := by
  let a := (Finset.univ : Finset ι).toList
  have ha : a.Nodup := Finset.nodup_toList _
  have hall : ∀ i, i ∈ a := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  exact uniform_of_product a ha hall hz hs
    (dominated_of_leads fun i => face_bound ha (hall i) hb (hd i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
