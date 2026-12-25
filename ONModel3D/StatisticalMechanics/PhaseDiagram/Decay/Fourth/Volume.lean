module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Sample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Functional
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Result
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Shell

/-! The deficits of the boxes and the bounds of all four window forms by them,
summable/average.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The indicator of a lattice box. -/
def cube (r : ℕ) : Site →₀ ℝ :=
  Finsupp.onFinset (box r) (fun x => if x ∈ box r then 1 else 0) fun x hx => by
    by_contra h
    exact hx (ite_eq_right h)

theorem cube_apply (r : ℕ) (x : Site) : cube r x = if x ∈ box r then 1 else 0 := rfl

theorem cube_nonneg (r : ℕ) : 0 ≤ cube r := fun x => by
  rw [cube_apply]
  split_ifs <;> simp

/-- The indicator of the box of radius `2 ^ n` in the physical space. -/
def unitCube (n : ℕ) (x : Space) : ℝ := if ∀ l, |x l| ≤ 2^n then 1 else 0

theorem unitCube_nonneg (n : ℕ) (x : Space) : 0 ≤ unitCube n x := by
  unfold unitCube
  split_ifs <;> simp

theorem unitCube_window (n : ℕ) : Window (unitCube n) := by
  refine .of_le (C := 1) (K := 3 * 2^n) (fun x => ?_) fun x hx => ?_
  · unfold unitCube
    split_ifs <;> simp
  · have h : ∀ l, |x l| ≤ 2^n := by
      by_contra h
      exact hx (ite_eq_right h)
    refine (norm_le_sum x).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => h l).trans_eq ?_)
    simp

/-- The deficit of the box of radius `2 ^ k` in infrared units. -/
def deficit (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (k : ℕ) : ℝ :=
  form i j ν (cube (2^k)) (cube (2^k)) (cube (2^k)) (cube (2^k)) / 1024^k

theorem sample_unitCube {n k : ℕ} (h : n ≤ k) : sample k (unitCube n) = cube (2^(k+n)) := by
  ext x
  have h4 : (2:ℤ)^(k+n) ≤ 4^k := by
    rw [show (4:ℤ) = 2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (∀ l, |dyadic k x l| ≤ 2^n) ↔ x ∈ box (2^(k+n)) := by
    rw [mem_box]
    refine forall_congr' fun l => ?_
    rw [dyadic_apply,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^k),
      div_le_iff₀ (by positivity),← pow_add,add_comm n]
    push_cast
    rw [← Int.cast_abs]
    exact_mod_cast Iff.rfl
  rw [sample_apply,cube_apply]
  simp only [unitCube,he]
  by_cases hx : x ∈ box (2^(k+n))
  · have : x ∈ box (4^k) := by
      rw [mem_box] at hx ⊢
      intro l
      push_cast at hx ⊢
      exact (hx l).trans h4
    simp [hx,this]
  · simp [hx]

theorem scaled_unitCube (hs : IsSpinSymmetric ν) {n k : ℕ} (h : n ≤ k) :
    scaled i j hs k (unitCube n) (unitCube n) (unitCube n) (unitCube n) =
      1024^n * deficit i j ν (k+n) := by
  rw [scaled_apply,sample_unitCube h,deficit,pow_add (1024:ℝ),mul_comm ((1024:ℝ)^k),
    ← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]

/-- Any four windows in units of a box, summable/average.md (1). -/
theorem scaled_le (hs : IsSpinSymmetric ν)
    (hp : ∀ f h k : Site →₀ ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ form i j ν f f h k)
    {f g h l : Space → ℝ} {n k : ℕ} (hk : n ≤ k) {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (lf : ∀ x, |f x| ≤ a * unitCube n x)
    (lg : ∀ x, |g x| ≤ b * unitCube n x) (lh : ∀ x, |h x| ≤ c * unitCube n x)
    (ll : ∀ x, |l x| ≤ e * unitCube n x) :
    |scaled i j hs k f g h l| ≤ a * b * c * e * (1024^n * deficit i j ν (k+n)) := by
  rw [← scaled_unitCube hs hk]
  exact (scaled_positive hs hp k).abs_le_scale (unitCube_window n) ha hb hc he lf lg lh ll

/-- Any four lattice windows below one window. -/
theorem form_le (hs : IsSpinSymmetric ν)
    (hp : ∀ f h k : Site →₀ ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ form i j ν f f h k)
    {f g h l W : Site →₀ ℝ} {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (lf : ∀ x, |f x| ≤ a * W x) (lg : ∀ x, |g x| ≤ b * W x)
    (lh : ∀ x, |h x| ≤ c * W x) (ll : ∀ x, |l x| ≤ e * W x) :
    |form i j ν f g h l| ≤ a * b * c * e * form i j ν W W W W := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, ∀ x ∈ W.support, ∀ l, |x l| ≤ r := by
    refine ⟨∑ x ∈ W.support, ∑ l, (x l).natAbs,fun x hx l => ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.single_le_sum (f := fun l => (x l).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun x : Site => ∑ l, (x l).natAbs)
        (fun _ _ => Nat.zero_le _) hx)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, r ≤ 4^k := ⟨r,(Nat.lt_pow_self (by norm_num)).le⟩
  have hW : W.support ⊆ box (4^k) := fun x hx => mem_box.mpr fun l =>
    (hr x hx l).trans (by exact_mod_cast hk)
  have hu {u : Site →₀ ℝ} {t : ℝ} (lu : ∀ x, |u x| ≤ t * W x) : u.support ⊆ box (4^k) := by
    intro x hx
    refine hW (Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp hx ?_)
    exact abs_nonpos_iff.mp ((lu x).trans_eq (by rw [h0,mul_zero]))
  have h := (scaled_positive hs hp k).abs_le_scale (lift_window k W) ha hb hc he
    (f := lift k f) (g := lift k g) (h := lift k h) (k := lift k l)
    (fun x => lf _) (fun x => lg _) (fun x => lh _) fun x => ll _
  rw [scaled_apply,scaled_apply,sample_lift (hu lf),sample_lift (hu lg),sample_lift (hu lh),
    sample_lift (hu ll),sample_lift hW,abs_div,abs_of_pos (by positivity : (0:ℝ) < 1024^k),
    ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (by positivity)).mp h

theorem deficit_nonneg (hp : ∀ f h k : Site →₀ ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ form i j ν f f h k)
    (k : ℕ) : 0 ≤ deficit i j ν k :=
  div_nonneg (hp _ _ _ (cube_nonneg _) (cube_nonneg _)) (by positivity)

/-- The two-point form as a double sum. -/
theorem green_eq (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν) (f g : Site →₀ ℝ) :
    green i ν f g = f.sum fun x a => g.sum fun y b => a * b * (spinTwoPoint ν (y-x) / N) := by
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => (σ x).val i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hi (x y : Site) : Integrable (fun σ : SpinConfiguration N =>
      f x * (σ x).val i * (g y * (σ y).val i)) ν.toMeasure :=
    integrable ((continuous_const.mul (hc x)).mul (continuous_const.mul (hc y)))
  simp only [green,field,Finsupp.sum,Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hs.coordinate_pair ht i x y,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  ring

/-- Infrared units of the two-point form. -/
theorem exists_green_bound (h : Threshold.BoundaryState β ν) (hs : IsSpinSymmetric ν)
    (i : Fin N) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ f g : Site →₀ ℝ,
      (∀ x, |f x| ≤ cube (2^k) x) → (∀ x, |g x| ≤ cube (2^k) x) →
      |green i ν f g| ≤ C * 32^k := by
  obtain ⟨C,hC,hb⟩ := OrderedPhase.Longitudinal.exists_box_decay_bound
  refine ⟨375*C,by positivity,fun k f g hf hg => ?_⟩
  have hu {u : Site →₀ ℝ} (hu : ∀ x, |u x| ≤ cube (2^k) x) :
      u.support ⊆ box (2^k) ∧ ∀ x, |u x| ≤ 1 := by
    refine ⟨fun x hx => by_contra fun h0 => Finsupp.mem_support_iff.mp hx ?_,fun x => ?_⟩
    · exact abs_nonpos_iff.mp ((hu x).trans_eq (by rw [cube_apply,ite_eq_right h0]))
    · refine (hu x).trans ?_
      rw [cube_apply]
      split_ifs <;> simp
  have hN : (1:ℝ) ≤ N := by exact_mod_cast N.pos
  have e (x : Site) (a : ℝ) : (g.sum fun y b => a * b * (spinTwoPoint ν (y-x) / N)) =
      ∑ y ∈ box (2^k), a * g y * (spinTwoPoint ν (y-x) / N) :=
    Finsupp.sum_of_support_subset g (hu hg).1 _ fun _ _ => by ring
  simp only [green_eq hs h.stationary,e]
  rw [Finsupp.sum_of_support_subset f (hu hf).1 _ fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by ring]
  have hs5 : ((2^k : ℕ) : ℝ)^5 = 32^k := by
    push_cast
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hb (2^k) Nat.one_le_two_pow)
    (by norm_num : (0:ℝ) ≤ 375)).trans_eq (by rw [hs5]; ring))
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  obtain ⟨h0,h1⟩ := h.point (y-x)
  rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg h0 (by positivity))]
  refine (mul_le_of_le_one_left (div_nonneg h0 (by positivity))
    ((mul_le_mul ((hu hf).2 x) ((hu hg).2 y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans ?_
  refine (div_le_self h0 hN).trans (h1.trans_eq ?_)
  rw [dist_eq_norm,sub_zero,← dist_eq_norm,dist_comm,mul_one_div]

theorem form_self_le (f : Site →₀ ℝ) : form i j ν f f f f ≤ green i ν f f ^ 2 := by
  have h : form i j ν f f f f = cross i j ν f f f f := by rw [form]; ring
  rw [h,cross,sq]
  exact sub_le_self _ (integral_nonneg fun σ => mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem exists_deficit_bound (h : Threshold.BoundaryState β ν) (hs : IsSpinSymmetric ν)
    (i j : Fin N) : ∃ C : ℝ, ∀ k, deficit i j ν k ≤ C := by
  obtain ⟨C,hC,hb⟩ := exists_green_bound h hs i
  refine ⟨C^2,fun k => ?_⟩
  have hc : ∀ x, |cube (2^k) x| ≤ cube (2^k) x := fun x => (abs_of_nonneg (cube_nonneg _ x)).le
  rw [deficit,div_le_iff₀ (by positivity)]
  refine (form_self_le _).trans ?_
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (hb k _ _ hc hc) 2).trans_eq ?_
  rw [mul_pow,← pow_mul,mul_comm k,pow_mul]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
