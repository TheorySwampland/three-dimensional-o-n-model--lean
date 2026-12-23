module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Chains

/-! Read a path operator at unit radii in units of the vacuum. Every kernel here is capped by a finite multiple of the vacuum at all smaller radii, so its readings are finite and additive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {F G H : Reading I} {k l : Kernel I} {c d : ℝ≥0∞}

omit [DecidableEq I] in
/-- The normalized value at unit radii. -/
def nu (F : Reading I) : ℝ := (F 1 / Z g 1).toReal

/-- A reading below c times the vacuum at all radii at most one. -/
def Below (F : Reading I) (c : ℝ≥0∞) : Prop := ∀ r, 0 ≤ r → r ≤ 1 → F r ≤ c * Z g r

/-- A kernel whose action on the vacuum is at most c times the vacuum. -/
def Capped (k : Kernel I) (c : ℝ≥0∞) : Prop := Below g (act k (Z g)) c

variable {g}

omit [DecidableEq I] in
theorem nu_nonneg : 0 ≤ nu g F := ENNReal.toReal_nonneg

omit [DecidableEq I] in
theorem Below.top (h : Below g F c) (hc : c ≠ ∞) : F 1 / Z g 1 ≠ ∞ := by
  refine ne_top_of_le_ne_top hc ((ENNReal.div_le_iff (Z_pos g 1).ne' (Z_top g 1)).mpr ?_)
  exact h 1 zero_le_one le_rfl

omit [DecidableEq I] in
theorem Below.nu_le (h : Below g F c) (hc : c ≠ ∞) : nu g F ≤ c.toReal :=
  ENNReal.toReal_mono hc ((ENNReal.div_le_iff (Z_pos g 1).ne' (Z_top g 1)).mpr
    (h 1 zero_le_one le_rfl))

omit [DecidableEq I] in
theorem Below.of_le (h : Below g F c) (hh : ∀ r, 0 ≤ r → r ≤ 1 → G r ≤ F r) : Below g G c :=
  fun r hr hu => (hh r hr hu).trans (h r hr hu)

omit [DecidableEq I] in
theorem Below.weaken (h : Below g F c) (hh : c ≤ d) : Below g F d :=
  fun r hr hu => (h r hr hu).trans (mul_le_mul_left hh _)

theorem Capped.act (hk : Capped g k c) (h : Below g F d) : Below g (Chain.act k F) (d*c) := by
  intro r hr hu
  refine (Marks.below k hr fun s hs hu' => h s hs (hu'.trans hu)).trans ?_
  rw [act_scale k (measurable_Z g),mul_assoc]
  exact mul_le_mul_right (hk r hr hu) d

theorem Capped.cat [Countable I] (hk : Capped g k c) (hl : Capped g l d) :
    Capped g (Site.cat k l) (d*c) := by
  unfold Capped
  rw [act_cat k l (measurable_Z g)]
  exact hk.act hl

theorem capped_mix {v w : I → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Capped g (mix g v w) (ENNReal.ofReal ((∑ i, v i) * ∑ i, w i)) := by
  intro r hr hu
  have hone : lift g (fun _ => 1) = Z g := funext fun s => by
    rw [lift,ENNReal.ofReal_one,mul_one]
  rw [← hone,mix_lift g hr hv hw continuous_const (fun _ => zero_le_one),mul_comm]
  rw [show lift g (fun _ => 1) r = Z g r from congrFun hone r]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (hv i)
  refine mul_le_of_le_one_right (hw b) ?_
  have he := extract g hr i 0 (Pi.single b 1)
  rw [zero_add,Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun j _ hj => by
    rw [Pi.single_eq_of_ne hj,Nat.cast_zero,zero_mul],Pi.single_eq_same,Nat.cast_one,one_mul,
    tsub_self] at he
  simp only [Sector.residual_zero] at he
  rw [← he]
  exact Sector.residual_le_one g hu _ _

theorem capped_blend {K : Type*} [Fintype K] {e : K → ℝ≥0∞} {b : K → Kernel I} {c : K → ℝ≥0∞}
    (h : ∀ y, Capped g (b y) (c y)) : Capped g (blend e b) (∑ y, e y * c y) := by
  intro r hr hu
  rw [act_blend,Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ => by
    rw [mul_assoc]
    exact mul_le_mul_right (h y r hr hu) _

omit [DecidableEq I] in
theorem nu_add (hF : F 1 / Z g 1 ≠ ∞) (hG : G 1 / Z g 1 ≠ ∞) (h : H 1 = F 1 + G 1) :
    nu g H = nu g F + nu g G := by
  rw [nu,h,ENNReal.add_div,ENNReal.toReal_add hF hG]
  rfl

omit [DecidableEq I] in
theorem nu_scale (n : ℕ) (h : H 1 = n * F 1) : nu g H = n * nu g F := by
  rw [nu,h,mul_div_assoc,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  rfl

omit [DecidableEq I] in
theorem nu_mono (hG : G 1 / Z g 1 ≠ ∞) (h : F 1 ≤ G 1) : nu g F ≤ nu g G :=
  ENNReal.toReal_mono hG (ENNReal.div_le_div_right h _)

variable (g)

theorem capped_arm {v ψ b : I → ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Capped g (arm g v ψ b) c := by
  refine ⟨_,?_,capped_blend fun y => (capped_mix hv (spot_nonneg y)).cat
    (capped_mix (spot_nonneg y) hb)⟩
  exact ENNReal.sum_ne_top.mpr fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem capped_bare (x y : I) : Capped g (bare g x y) 1 := by
  have h := capped_mix (g := g) (spot_nonneg x) (spot_nonneg y)
  unfold Capped at h ⊢
  rw [act_both] at h
  refine h.weaken (le_of_eq ?_)
  simp [spot]

theorem capped_ring (x : I) {ψ : I → ℝ} : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Capped g (ring g x ψ) c := by
  refine ⟨_,?_,capped_blend fun y => (capped_bare g x y).cat (capped_bare g y x)⟩
  exact ENNReal.sum_ne_top.mpr fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
