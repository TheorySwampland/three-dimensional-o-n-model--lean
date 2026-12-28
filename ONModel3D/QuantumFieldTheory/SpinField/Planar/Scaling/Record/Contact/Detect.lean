module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Sites

/-! One separated interior meeting suffices to detect both bridges
in a common grid cell. The stronger estimate retains multiplicity
at the packing scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter Thermal.Length NonGaussian

variable {β D K a A : ℝ} {B C L N i j t : ℕ}

theorem bounded_count (N C : ℕ) (a A : ℝ) (j t : ℕ) :
    Bounded (count (N := N) C a A j t) :=
  ⟨_,count_le C a A j t⟩

theorem count_mean (hb : 0 ≤ β) (N C : ℕ) (A : ℝ) (hij : i ≤ j)
    (hi : (2:ℝ)^i ≤ a * 2^j) (ht : 2^i ≤ t) :
    mean hb j (count (N := N) C a A j (2^i)) ≤
      ∑ z ∈ grid C i j, meanHit hb a A N t j z ^ 2 := by
  let F (z : Site) (u v : Leg N) := visit a A j t z u * visit a A j t z v
  have h (z : Site) (u v : Leg N) : F z u v ≤ 1 := by
    unfold F visit
    split <;> split <;> decide
  have hF : Bounded (fun u v => ∑ z ∈ grid C i j, F z u v) := by
    refine ⟨(grid C i j).card,fun u v => ?_⟩
    simpa using Finset.sum_le_sum (s := grid C i j) (fun z _ => h z u v)
  refine (mean_le hb j hF (count_grid C A hij hi ht)).trans_eq ?_
  rw [mean_sum hb j _ F (fun z => ⟨1,h z⟩)]
  exact Finset.sum_congr rfl fun z _ => mean_product hb a A N j t z

theorem detect_one (hb : 0 ≤ β) (hB : 1 ≤ B) (hij : i ≤ j) (hi : (2:ℝ)^i ≤ a * 2^j)
    (hK : (3 * ((C:ℝ)+1))^3 ≤ K)
    (hm : g β j ^ 2 ≤ K * mean hb j (meeting (N := N) C a A j)) :
    ∃ Z : Finset Site, (Z.card : ℝ) ≤ K * ((2 : ℝ)^j / 2^i)^3 ∧
      g β j ^ 2 ≤ K * ∑ z ∈ Z, meanHit hb a A N (B*2^i) j z ^ 2 := by
  have hp : 0 ≤ K := le_trans (by positivity) hK
  refine ⟨grid C i j,(grid_card C hij).trans (mul_le_mul_of_nonneg_right hK (by positivity)),
    hm.trans (mul_le_mul_of_nonneg_left ?_ hp)⟩
  exact (mean_le hb j (bounded_count N C a A j (2^i)) (meeting_le C a A j (2^i))).trans
    (count_mean hb N C A hij hi (Nat.le_mul_of_pos_left _ hB))

/-- The detection premise for the two-endpoint meeting estimate, from
one macroscopic event that is independent of the small scale. -/
theorem detect (hB : 1 ≤ B) (hL : 1 ≤ a * 2^L) (hK : (3 * ((C:ℝ)+1))^3 ≤ K)
    (hm : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ j : ℕ,
      L ≤ j → (2:ℝ)^j * Thermal.m β ≤ D → ∃ᶠ N in atTop,
        g β j ^ 2 ≤ K * mean (in_band hb).1.le j (meeting (N := N) C a A j))
    (β : ℝ) (hb : β ∈ Set.Icc (betaChi/2) betaChi) (i j : ℕ)
    (hij : i + L ≤ j) (hw : (2:ℝ)^j * Thermal.m β ≤ D) :
    ∃ᶠ N in atTop, ∃ Z : Finset Site, (Z.card : ℝ) ≤ K * ((2 : ℝ)^j / 2^i)^3 ∧
      g β j ^ 2 ≤ K * ∑ z ∈ Z, meanHit (in_band hb).1.le a A N (B*2^i) j z ^ 2 := by
  have ha : 0 < a := pos_of_mul_pos_left (zero_lt_one.trans_le hL) (by positivity)
  apply (hm β hb j (by omega) hw).mono
  intro N hN
  refine detect_one (in_band hb).1.le hB (by omega) ?_ hK hN
  calc
    _ ≤ (a * 2^L) * 2^i := le_mul_of_one_le_left (by positivity) hL
    _ = a * 2^(i+L) := by rw [add_comm,pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hij) ha.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
