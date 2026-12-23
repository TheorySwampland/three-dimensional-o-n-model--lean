module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Separate

/-! The killed kernel of a test potential. The lost kernel is lower semicontinuous in the end point, so its comparison with the continuous free kernel on test functions holds at every point off the diagonal. Both mark identities then hold everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction

variable {U : Space → ℝ≥0∞} {v b : Space → ℝ} {x y z : Space}

/-- Composition of two kernels through the marks of a potential. -/
def comp (w : Space → ℝ≥0∞) (A B : Space → Space → ℝ≥0∞) (x y : Space) : ℝ≥0∞ :=
  ∫⁻ z, A x z * w z * B z y

/-- The translation invariant kernel. -/
def free (U : Space → ℝ≥0∞) (x y : Space) : ℝ≥0∞ := U (x-y)

theorem Test.pot_lintegral (hb : Test b) (h : Green U) (x : Space) :
    (∫⁻ y, U (x-y) * ENNReal.ofReal (b y)) = ENNReal.ofReal (hb.pot h x) := by
  rw [hb.pot_apply,Kernel.pot,ofReal_integral_eq_lintegral_ofReal (h.integrable hb.continuous hb.compact x)
    (ae_of_all _ fun y => mul_nonneg ENNReal.toReal_nonneg (hb.nonneg y))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_off x] with y hy
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (h.finite _ (sub_ne_zero.mpr hy.symm))]

/-- A strict inequality of densities on an open set is seen by some test. -/
theorem exists_gap {f g : Space → ℝ≥0∞} {p q : ℝ≥0∞} {O : Set Space} (hO : IsOpen O) (hy : y ∈ O)
    (hf : ∀ z ∈ O, f z ≤ p) (hg : ∀ z ∈ O, q ≤ g z) (hq : p < q) :
    ∃ b, Test b ∧ (∫⁻ z, f z * ENNReal.ofReal (b z)) < ∫⁻ z, g z * ENNReal.ofReal (b z) := by
  obtain ⟨b,hb,h₁,h₀⟩ := exists_test hO hy
  have hm : Measurable fun z => ENNReal.ofReal (b z) := hb.continuous.measurable.ennreal_ofReal
  refine ⟨b,hb,?_⟩
  have ha : (∫⁻ z, f z * ENNReal.ofReal (b z)) ≤ p * ∫⁻ z, ENNReal.ofReal (b z) := by
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ O
    · exact mul_le_mul_left (hf z hz) _
    · simp [h₀ z hz]
  have hd : q * (∫⁻ z, ENNReal.ofReal (b z)) ≤ ∫⁻ z, g z * ENNReal.ofReal (b z) := by
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ O
    · exact mul_le_mul_left (hg z hz) _
    · simp [h₀ z hz]
  exact (ha.trans_lt (ENNReal.mul_lt_mul_left (hb.lintegral_pos h₁) hb.lintegral_finite hq)).trans_le hd

variable (hv : Test v) (h : Green U)

/-- The kernel that survives the killing, infinite on the diagonal. -/
def Test.kill (x y : Space) : ℝ≥0∞ := if x = y then ∞ else U (x-y) - hv.lost h x y

theorem Test.kill_measurable : Measurable fun p : Space × Space => hv.kill h p.1 p.2 :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
    ((h.continuous.measurable.comp (measurable_fst.sub measurable_snd)).sub (hv.lost_measurable h))

theorem Test.lost_right (n : ℕ) (x : Space) :
    Continuous fun z => hv.res h (hv.step h (h.pole n z)) x := by
  have hk : Continuous fun y => hv.res h (hv.step h (h.pole n y)) :=
    (hv.res h).continuous.comp ((hv.step h).continuous.comp (h.pole_continuous n))
  exact hk.eval continuous_const

theorem Test.lost_section_measurable (x : Space) : Measurable (hv.lost h x) :=
  Measurable.of_uncurry_left (f := hv.lost h) (hv.lost_measurable h)

theorem Test.kill_section_measurable (x : Space) : Measurable (hv.kill h x) :=
  Measurable.of_uncurry_left (f := hv.kill h) (hv.kill_measurable h)

variable (hB : Bridged U v)
include hB

theorem Test.split_pot (hb : Test b) (x : Space) :
    ENNReal.ofReal (hb.pot h x) = ENNReal.ofReal (hv.res h (hb.pot h) x) +
      ENNReal.ofReal (hv.res h (hv.step h (hb.pot h)) x) := by
  rw [← ENNReal.ofReal_add (hv.res_pot h hB hb x).1
    (hv.lost_bound h hB _ (fun z => pot_nonneg hb.nonneg z) x).1]
  exact congrArg (fun f : Space →ᵇ ℝ => ENNReal.ofReal (f x)) (hv.res_left h hB (hb.pot h)).symm

/-- The lost part never exceeds the free kernel. -/
theorem Test.lost_le (x y : Space) : hv.lost h x y ≤ U (x-y) := by
  by_contra! hc
  obtain ⟨p,hp,hc⟩ := exists_between hc
  obtain ⟨q,hq,hc⟩ := exists_between hc
  obtain ⟨n,hn'⟩ := lt_iSup_iff.mp hc
  have hs : Continuous fun z => ENNReal.ofReal (hv.res h (hv.step h (h.pole n z)) x) :=
    ENNReal.continuous_ofReal.comp (hv.lost_right h n x)
  have hu : Continuous fun z => U (x-z) := h.continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨b,hb,hlt⟩ := exists_gap (y := y) (f := fun z => U (x-z)) (g := hv.lost h x)
    ((isOpen_lt hu (continuous_const (y := p))).inter (isOpen_lt (continuous_const (y := q)) hs))
    ⟨hp,hn'⟩ (fun z hz => hz.1.le) (fun z hz => hz.2.le.trans (le_iSup (fun n : ℕ =>
      ENNReal.ofReal (hv.res h (hv.step h (h.pole n z)) x)) n)) hq
  have ha := (hb.pot_lintegral h x).trans (hv.split_pot h hB hb x)
  have hd := hv.lost_test h hB hb x
  have hk := (ha.symm.trans_lt hlt).trans_eq hd
  exact absurd hk (not_lt.mpr le_add_self)

theorem Test.kill_add_lost (x y : Space) : hv.kill h x y + hv.lost h x y = U (x-y) := by
  rcases eq_or_ne x y with rfl|hn
  · rw [Test.kill,ite_eq_left rfl,top_add,sub_self,h.origin]
  rw [Test.kill,ite_eq_right hn,tsub_add_cancel_of_le (hv.lost_le h hB x y)]

/-- The surviving kernel represents the resolvent of the potential. -/
theorem Test.kill_test (hb : Test b) (x : Space) :
    (∫⁻ y, hv.kill h x y * ENNReal.ofReal (b y)) = ENNReal.ofReal (hv.res h (hb.pot h) x) := by
  have hm : Measurable fun y => ENNReal.ofReal (b y) := hb.continuous.measurable.ennreal_ofReal
  have hl : Measurable fun y => hv.lost h x y := hv.lost_section_measurable h x
  have he : (∫⁻ y, U (x-y) * ENNReal.ofReal (b y)) =
      (∫⁻ y, hv.kill h x y * ENNReal.ofReal (b y)) +
        ∫⁻ y, hv.lost h x y * ENNReal.ofReal (b y) := by
    have hp : Measurable fun y => hv.lost h x y * ENNReal.ofReal (b y) := hl.mul hm
    rw [← lintegral_add_right _ hp]
    exact lintegral_congr fun y => by rw [← add_mul,hv.kill_add_lost h hB x y]
  have ha := (hb.pot_lintegral h x).trans (hv.split_pot h hB hb x)
  have hd := congrArg ((∫⁻ y, hv.kill h x y * ENNReal.ofReal (b y)) + ·) (hv.lost_test h hB hb x)
  have hk := (he.trans hd).symm.trans ha
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hk

/-- The lost kernel is one mark followed by the free kernel. -/
theorem Test.lost_eq (x y : Space) :
    hv.lost h x y = comp (fun z => ENNReal.ofReal (v z)) (hv.kill h) (free U) x y := by
  have hk : Measurable fun z => hv.kill h x z := hv.kill_section_measurable h x
  have hw : Measurable fun z => ENNReal.ofReal (v z) := hv.continuous.measurable.ennreal_ofReal
  have hu : Measurable fun z => U (z-y) := h.continuous.measurable.comp (measurable_id.sub_const y)
  have hn (n : ℕ) : ENNReal.ofReal (hv.res h (hv.step h (h.pole n y)) x) =
      ∫⁻ z, hv.kill h x z * ENNReal.ofReal (v z) * min (U (z-y)) n := by
    obtain ⟨hb,he⟩ := hv.step_pot h (h.pole n y) (fun z => trunc_nonneg U n _)
    rw [he,← hv.kill_test h hB hb x]
    exact lintegral_congr fun z => by
      rw [ENNReal.ofReal_mul (hv.nonneg z),h.pole_apply,trunc_ofReal,mul_assoc]
  rw [Test.lost]
  simp_rw [hn]
  rw [← lintegral_iSup (f := fun n z => hv.kill h x z * ENNReal.ofReal (v z) * min (U (z-y)) (n:ℝ≥0∞))
    (fun n => (hk.mul hw).mul (hu.min measurable_const))
    (fun n m hnm z => mul_le_mul_right (min_le_min_left _ (by exact_mod_cast hnm)) _)]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.mul_iSup]
  congr 1
  refine le_antisymm (iSup_le fun n => min_le_left _ _) ?_
  refine le_of_forall_lt fun s hs => ?_
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hs)
  exact lt_iSup_iff.mpr ⟨n,lt_min hs hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
