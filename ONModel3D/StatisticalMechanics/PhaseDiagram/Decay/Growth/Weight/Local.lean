module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Weights at one double centre, large-charge/tensorhardy.md, 从标签交换到逐腿权.
There are `f` fixed and `a` auxiliary legs, `r` is the root of the dipole, `d` the
price of a lonely leg and `b` the price of a double label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

def ordinary (r d : ℝ) (c : ℕ) : ℝ := if c = 1 then d else r^c

/-- The weight of an auxiliary table. -/
def assisted (r d b : ℝ) (f a : ℕ) : ℝ := if f = 2 then b*r^a else ordinary r d (f+a)

/-- The weight in the recursion, where a double label without auxiliary leg is improved. -/
def improved (r d b : ℝ) (f a : ℕ) : ℝ := if f = 2 ∧ a = 0 then b*d/r else assisted r d b f a

variable {r d b : ℝ}

theorem ordinary_nonneg (hr : 0 < r) (hd : 0 < d) (c : ℕ) : 0 ≤ ordinary r d c := by
  unfold ordinary; split_ifs <;> positivity

theorem assisted_nonneg (hr : 0 < r) (hd : 0 < d) (hb : 0 ≤ b) (f a : ℕ) :
    0 ≤ assisted r d b f a := by
  unfold assisted
  split_ifs
  · positivity
  · exact ordinary_nonneg hr hd _

theorem improved_nonneg (hr : 0 < r) (hd : 0 < d) (hb : 0 ≤ b) (f a : ℕ) :
    0 ≤ improved r d b f a := by
  unfold improved
  split_ifs
  · positivity
  · exact assisted_nonneg hr hd hb _ _

theorem ordinary_le (hdr : d ≤ r) (c : ℕ) : ordinary r d c ≤ r^c := by
  unfold ordinary
  split_ifs with h
  · simpa [h] using hdr
  · exact le_rfl

theorem ordinary_mul (hr : 0 < r) (hd : 0 < d) (hdr : d ≤ r) (c e : ℕ) :
    ordinary r d c * ordinary r d e ≤ ordinary r d (c+e) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [ordinary]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [ordinary]
  refine (mul_le_mul (ordinary_le hdr c) (ordinary_le hdr e) (ordinary_nonneg hr hd e)
    (by positivity)).trans_eq ?_
  rw [ordinary,ite_eq_right (by omega),pow_add]

theorem assisted_mul (hr : 0 < r) (hd : 0 < d) (hdr : d ≤ r) (hb : 0 ≤ b) {f a e c : ℕ}
    (h : f+e ≤ 1 ∨ f = 2 ∧ e = 0) :
    assisted r d b f a * assisted r d b e c ≤ assisted r d b (f+e) (a+c) := by
  rcases h with h | ⟨rfl,rfl⟩
  · rw [assisted,ite_eq_right (by omega),assisted,ite_eq_right (by omega),assisted,ite_eq_right (by omega)]
    exact (ordinary_mul hr hd hdr _ _).trans_eq (by congr 1; omega)
  · simp only [assisted,ite_true,OfNat.zero_ne_ofNat,ite_false,Nat.zero_add,Nat.add_zero,pow_add]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ordinary_le hdr c) (by positivity)

/-- The possible changes at a centre in one exchange. The first table passes from
`f,a` to `f',a'` and the auxiliary table from `q,c` to `p,e`. -/
inductive Shift (f a f' a' p e q c : ℕ) : Prop
  | keep (_ : f' = f) (_ : a' = a) (_ : p = 0) (_ : e = 0) (_ : q = 0) (_ : c = 0)
  | hold (_ : f' = f) (_ : a' = a) (_ : p = 1) (_ : e = 1) (_ : q = 1) (_ : c = 1)
  | move (_ : f = 2) (_ : f' = 1) (_ : a' = a) (_ : p = 2) (_ : e = 1) (_ : q = 1) (_ : c = 1)
  | both (_ : f = 2) (_ : f' = 1) (_ : a = a'+1) (_ : p = 2) (_ : e = 2) (_ : q = 1) (_ : c = 1)
  | back (_ : f = 2) (_ : f' = 2) (_ : a' = a+1) (_ : p = 1) (_ : e = 0) (_ : q = 1) (_ : c = 1)
  | lone (_ : f = 1) (_ : f' = 0) (_ : a' = a) (_ : p = 1) (_ : e = 0) (_ : q = 0) (_ : c = 0)
  | away (_ : f' = f) (_ : a = a'+1) (_ : p = 0) (_ : e = 1) (_ : q = 0) (_ : c = 0)

private theorem double : ordinary r d (1+1) = r^2 := by simp [ordinary]

private theorem lonely (hr : 0 < r) (hd : 0 < d) (hdr : d ≤ r) (c : ℕ) :
    ordinary r d c * d ≤ ordinary r d (c+1) := by
  simpa [ordinary] using ordinary_mul hr hd hdr c 1

theorem Shift.auxiliary_le (hr : 0 < r) (hd : 0 < d) (hdr : d ≤ r) (hb : 0 ≤ b)
    {f a f' a' p e q c : ℕ} (h : Shift f a f' a' p e q c) :
    assisted r d b f' a' * assisted r d b p e ≤ assisted r d b f a * assisted r d b q c := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact le_rfl
  · exact le_rfl
  · have := mul_le_mul_of_nonneg_right (ordinary_le hdr (1+a')) (show 0 ≤ b*r by positivity)
    simp only [assisted,ite_true,OfNat.one_ne_ofNat,ite_false,pow_one]
    refine this.trans_eq ?_
    rw [double]; ring
  · have := mul_le_mul_of_nonneg_right (ordinary_le hdr (1+a')) (show 0 ≤ b*r^2 by positivity)
    simp only [assisted,ite_true,OfNat.one_ne_ofNat,ite_false]
    refine this.trans_eq ?_
    rw [double]; ring
  · have := mul_le_mul_of_nonneg_left hdr (show 0 ≤ b*r^(a+1) by positivity)
    simp only [assisted,ite_true,OfNat.one_ne_ofNat,ite_false]
    refine this.trans_eq ?_
    rw [double]; ring
  · have := lonely hr hd hdr a'
    simpa [assisted,ordinary,Nat.add_comm] using this
  · by_cases hf : f' = 2
    · subst hf
      have := mul_le_mul_of_nonneg_left hdr (show 0 ≤ b*r^a' by positivity)
      simp only [assisted,ite_true,OfNat.zero_ne_ofNat,ite_false]
      refine (show _ = b*r^a'*d by simp [ordinary]).trans_le (this.trans_eq ?_)
      rw [show ordinary r d (0+0) = 1 by simp [ordinary]]; ring
    · have := lonely hr hd hdr (f'+a')
      simpa [assisted,ordinary,hf,Nat.add_assoc] using this

theorem improved_le (hr : 0 < r) (hdr : d ≤ r) (hb : 0 ≤ b) (f a : ℕ) :
    improved r d b f a ≤ assisted r d b f a := by
  unfold improved
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    simp only [assisted,ite_true,pow_zero,mul_one]
    rw [div_le_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hdr hb
  · exact le_rfl

/-- The improvement of a double label is paid by the lonely leg it leaves behind. -/
theorem Shift.recursion_le (hr : 0 < r) (hd : 0 < d) (hdr : d ≤ r) (hb : 0 ≤ b)
    {f a f' a' p e q c : ℕ} (h : Shift f a f' a' p e q c) :
    improved r d b f' a' * assisted r d b p e ≤ improved r d b f a * assisted r d b q c := by
  by_cases hz : f = 2 ∧ a = 0
  · obtain ⟨rfl,rfl⟩ := hz
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨-,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨-,-,h,-,-,-,-⟩ | ⟨-,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨h,-,-,-,-,-,-⟩ |
      ⟨-,h,-,-,-,-⟩
    · exact le_rfl
    · exact le_rfl
    · refine le_of_eq ?_
      simp only [improved,assisted,ordinary]
      norm_num
      field_simp
    · omega
    · refine le_of_eq ?_
      simp only [improved,assisted,ordinary]
      norm_num
      field_simp
    · omega
    · omega
  · refine (mul_le_mul_of_nonneg_right (improved_le hr hdr hb _ _)
      (assisted_nonneg hr hd hb _ _)).trans ((h.auxiliary_le hr hd hdr hb).trans_eq ?_)
    rw [improved,ite_eq_right hz]

/-- A weight in the first table compatible with every exchange. -/
def Good (g : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ r d b, 0 < r → 0 < d → d ≤ r → 0 ≤ b → (∀ f a, 0 ≤ g r d b f a) ∧
    ∀ f a f' a' p e q c, Shift f a f' a' p e q c →
      g r d b f' a' * assisted r d b p e ≤ g r d b f a * assisted r d b q c

theorem good_assisted : Good assisted := fun _ _ _ hr hd hdr hb =>
  ⟨assisted_nonneg hr hd hb,fun _ _ _ _ _ _ _ _ h => h.auxiliary_le hr hd hdr hb⟩

theorem good_improved : Good improved := fun _ _ _ hr hd hdr hb =>
  ⟨improved_nonneg hr hd hb,fun _ _ _ _ _ _ _ _ h => h.recursion_le hr hd hdr hb⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
