module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Average
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed.Polar

/-! The mass of one mark near a pair of legs is the mass near an endpoint times the pair of legs. The factor is common to all controlled leg windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open Speed (Shells Nested mixed_ge common)
open scoped ENNReal Topology

/-- A leg window whose translates up to δ stay below one multiple of the master window. -/
structure Held (t : ℝ) (B : Point 2 → ℝ) (δ : ℝ) (b : Point 2 → ℝ) : Prop extends Under t B b where
  shift : ∃ D : ℝ, 0 ≤ D ∧ b ≤ D • B ∧ ∀ q : Point 2, ‖q‖ ≤ δ → Leg t (move q b) ∧ move q b ≤ D • B

variable {F : Field} {t C δ ε : ℝ} {B a b : Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {V : Ultrafilter ℕ}

theorem Held.add (ha : Held t B δ a) (hb : Held t B δ b) : Held t B δ (a+b) := by
  obtain ⟨D,hD,h₁,h₂⟩ := ha.shift
  obtain ⟨E,hE,h₃,h₄⟩ := hb.shift
  refine ⟨ha.toUnder.add hb.toUnder,D+E,add_nonneg hD hE,by rw [add_smul]; exact add_le_add h₁ h₃,
    fun q hq => ⟨(h₂ q hq).1.add (h₄ q hq).1,?_⟩⟩
  rw [add_smul]
  exact add_le_add (h₂ q hq).2 (h₄ q hq).2

/-- The mass of a shell between the origin and one leg window, in units of the leg. -/
def outer (F : Field) (ψ : ℕ → Point 2 → ℝ) (b : Point 2 → ℝ) (k : ℕ) : ℝ :=
  (mass (ψ k) (F.w b 0)).toReal/F.A b 0

/-- The mass of a shell on one side of the origin between two leg windows. -/
def inner (F : Field) (ψ : ℕ → Point 2 → ℝ) (a b : Point 2 → ℝ) (k : ℕ) : ℝ :=
  (mass (ψ k) (F.n a b 0)).toReal

/-- The mass of two shells on the two sides of the origin. -/
def around (F : Field) (ψ : ℕ → Point 2 → ℝ) (b : Point 2 → ℝ) (k l : ℕ) : ℝ :=
  (double (ψ k) (ψ l) (F.s b b 0)).toReal

/-- The complete input for a list of shells. -/
structure Setting (F : Field) (t : ℝ) (B : Point 2 → ℝ) (C δ : ℝ) (ψ : ℕ → Point 2 → ℝ)
    (V : Ultrafilter ℕ) : Prop where
  law : Law F t
  timed : Timed F t
  master : Leg t B
  nonzero : B ≠ 0
  shell : Shell F t B C δ ψ
  finite : Finite F B (2*δ)
  radius : 0 ≤ δ
  half : 2*δ < t
  free : (V:Filter ℕ) ≤ atTop

namespace Setting
variable (S : Setting F t B C δ ψ V)
include S

theorem origin : ‖(0 : Point 2)‖ < t := by rw [norm_zero]; exact S.law.pos

theorem measurable_w (hb : Leg t b) : Measurable (F.w b 0) :=
  (S.law.measurable_w b hb).comp (measurable_const.prodMk measurable_id)

theorem measurable_n (ha : Leg t a) (hb : Leg t b) : Measurable (F.n a b 0) :=
  (S.law.measurable_n a b ha hb).comp (measurable_const.prodMk measurable_id)

theorem measurable_s (hb : Leg t b) : Measurable fun p : Point 2 × Point 2 => F.s b b 0 p.1 p.2 :=
  (S.law.measurable_s b b hb hb).comp (measurable_const.prodMk measurable_id)

theorem measurable_r (hb : Leg t b) : Measurable fun p : Point 2 × Point 2 => F.s b b p.1 0 p.2 :=
  (S.law.measurable_s b b hb hb).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem arm_top (hb : Leg t b) (k : ℕ) : mass (ψ k) (F.w b 0) ≠ ⊤ :=
  (S.law.form b b 0 _ hb hb S.origin (S.shell.mark k)).1

theorem cross_top (ha : Leg t a) (hb : Leg t b) (k : ℕ) : mass (ψ k) (F.n a b 0) ≠ ⊤ :=
  (S.law.form a b 0 _ ha hb S.origin (S.shell.mark k)).2.1

theorem both_top (hb : Leg t b) (k l : ℕ) : double (ψ k) (ψ l) (F.s b b 0) ≠ ⊤ :=
  ne_top_of_le_ne_top (S.law.form b b 0 _ hb hb S.origin ((S.shell.mark k).add (S.shell.mark l))).2.2.1
    (double_mono fun y z _ _ => ⟨le_add_of_nonneg_right ((S.shell.mark l).nonneg y),
      le_add_of_nonneg_left ((S.shell.mark k).nonneg z),le_rfl⟩)

theorem side_top (hb : Held t B δ b) (h₀ : b ≠ 0) (k l : ℕ) :
    double (ψ k) (ψ l) (fun y z => F.s b b y 0 z) ≠ ⊤ := by
  obtain ⟨D,hD,h₁,h₂⟩ := hb.shift
  obtain ⟨C',hC⟩ := S.finite.round ((S.shell.mark k).add (S.shell.mark l))
    (fun y => by rw [Pi.add_apply,Pi.add_apply,S.shell.even,S.shell.even]) (fun y hy => by
      by_cases hk : ψ k y = 0
      · exact S.shell.tiny l y fun hl => hy (by rw [Pi.add_apply,hk,hl,add_zero])
      · exact S.shell.tiny k y hk) S.radius
  obtain ⟨K,hK,hk⟩ := S.law.inverse_bound hb.leg h₀ (show δ < t by linarith only [S.half,S.radius])
  exact ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (S.law.diagonal S.master hb.leg h₀ hC hD h₂ S.half hK hk))
    (double_mono fun y z _ _ => ⟨le_add_of_nonneg_right ((S.shell.mark l).nonneg y),
      le_add_of_nonneg_left ((S.shell.mark k).nonneg z),le_rfl⟩)

theorem outer_bound (hb : Held t B δ b) (h₀ : b ≠ 0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ k,
    0 ≤ outer F ψ b k ∧ outer F ψ b k ≤ K := by
  obtain ⟨D,hD,h₁,_⟩ := hb.shift
  have hA := S.law.positive_A b 0 hb.leg h₀ S.origin
  have hC := S.shell.bound
  refine ⟨D*C/F.A b 0,by positivity,fun k => ⟨div_nonneg ENNReal.toReal_nonneg hA.le,?_⟩⟩
  exact div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (S.shell.arm_le S.law S.master hb.leg hD h₁ k)) hA.le

theorem inner_bound (ha : Held t B δ a) (hb : Held t B δ b) : ∃ K : ℝ, 0 ≤ K ∧ ∀ k,
    0 ≤ inner F ψ a b k ∧ inner F ψ a b k ≤ K := by
  obtain ⟨D,hD,h₁,_⟩ := (ha.add hb).shift
  have hC := S.shell.bound
  refine ⟨D^2*C,by positivity,fun k => ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal
    (by positivity) (le_trans (mass_le fun y _ => ?_)
      (S.shell.cross_le S.law S.master (ha.add hb).leg hD h₁ k))⟩⟩
  exact ((S.law.linear_n b 0 y hb.leg).mono ha.leg (ha.add hb).leg
    (le_add_of_nonneg_right hb.leg.nonneg)).trans ((S.law.n_right (ha.add hb).leg).mono hb.leg
      (ha.add hb).leg (le_add_of_nonneg_left ha.leg.nonneg))

theorem around_comm (hb : Leg t b) (k l : ℕ) : around F ψ b k l = around F ψ b l k := by
  rw [around,around,double_swap (S.shell.mark k).continuous (S.shell.mark l).continuous (S.measurable_s hb)]
  exact congrArg ENNReal.toReal (congrArg _ (funext₂ fun y z => S.law.symm_s b b 0 z y))

/-- The form of a list of shells between two leg windows. -/
theorem form (ha : Leg t a) (hb : Leg t b) (T : Finset ℕ) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) :
    F.J a a 0*(∑ k ∈ T, u k*(mass (ψ k) (F.w b 0)).toReal)^2 -
      2*F.A a 0*(∑ k ∈ T, u k*(mass (ψ k) (F.w b 0)).toReal)*(∑ k ∈ T, u k*inner F ψ a b k) +
        F.A a 0^2*∑ k ∈ T, ∑ l ∈ T, u k*u l*around F ψ b k l ≤ 0 := by
  have hm := Mark.sum T S.law.pos fun k _ => (S.shell.mark k).smul (hu k)
  have := (S.law.form a b 0 _ ha hb S.origin hm).2.2.2
  rw [mass_real T hu S.shell.mark (S.measurable_w hb) (S.arm_top hb),
    mass_real T hu S.shell.mark (S.measurable_n ha hb) (S.cross_top ha hb),
    (double_real T hu S.shell.mark (S.measurable_s hb) (S.both_top hb)).2] at this
  simp only [inner,around]
  linarith only [this]

/-- One leg window at the shells. -/
theorem mean (hb : Held t B δ b) (h₀ : b ≠ 0) (hJ : 0 < F.J b b 0) : ∃ c : ℝ, 0 ≤ c ∧
    Tendsto (outer F ψ b) V (𝓝 c) ∧ Tendsto (inner F ψ b b) V (𝓝 (c*F.J b b 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ l in V, ∀ᶠ k in V, |around F ψ b k l-c^2*F.J b b 0| ≤ ε := by
  have h := S.law
  have hA := h.positive_A b 0 hb.leg h₀ S.origin
  obtain ⟨K₁,hK₁,h₁⟩ := S.outer_bound hb h₀
  obtain ⟨K₂,hK₂,h₂⟩ := S.inner_bound hb hb
  obtain ⟨D,hD,hle,hsh⟩ := hb.shift
  have h₃ : ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ k, double (ψ k) (ψ k) (fun y z => F.s b b y 0 z) ≤ ENNReal.ofReal K₃ := by
    obtain ⟨K,hK,hk⟩ := h.inverse_bound hb.leg h₀ (show δ < t by linarith only [S.half,S.radius])
    have hC := S.shell.bound
    exact ⟨4*K*D^3*(C*C),by positivity,fun k =>
      h.diagonal S.master hb.leg h₀ (S.shell.round k) hD hsh S.half hK hk⟩
  obtain ⟨K₃,hK₃,h₃⟩ := h₃
  obtain ⟨c,hc⟩ := Separation.bounded_limit V (.of_forall h₁)
  obtain ⟨n₀,hn⟩ := Separation.bounded_limit V (.of_forall h₂)
  have hC := S.shell.bound
  have hs (k l : ℕ) : 0 ≤ around F ψ b k l ∧ around F ψ b k l ≤
      2*(D*C*(D^2*C)+D*C*(D^2*C))/F.A b 0 := ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal
    (by positivity) (h.split_le hb.leg h₀ (by positivity) (by positivity) (by positivity) (by positivity)
      (S.shell.mark k) (S.shell.mark l) (S.shell.arm_le h S.master hb.leg hD hle k)
        (S.shell.cross_le h S.master hb.leg hD hle k) (S.shell.arm_le h S.master hb.leg hD hle l)
          (S.shell.cross_le h S.master hb.leg hD hle l))⟩
  choose σ' hσ' using fun l => Separation.bounded_limit V (.of_forall fun k => hs k l)
  have hσ₀ (l) : 0 ≤ σ' l := ge_of_tendsto' (hσ' l) fun k => (hs k l).1
  obtain ⟨σ,hσ⟩ := Separation.bounded_limit V (.of_forall fun l =>
    ⟨hσ₀ l,le_of_tendsto' (hσ' l) fun k => (hs k l).2⟩)
  have hσ₁ : 0 ≤ σ := ge_of_tendsto' hσ hσ₀
  have hlim (ε : ℝ) (hε : 0 < ε) : ∀ᶠ l in V, ∀ᶠ k in V, |around F ψ b k l-σ| ≤ ε := by
    filter_upwards [Metric.tendsto_nhds.mp hσ (ε/2) (half_pos hε)] with l hl
    filter_upwards [Metric.tendsto_nhds.mp (hσ' l) (ε/2) (half_pos hε)] with k hk
    rw [Real.dist_eq] at hk hl
    have := abs_sub_le (around F ψ b k l) (σ' l) σ
    linarith only [this,hk,hl]
  let r (k l : ℕ) : ℝ := (double (ψ k) (ψ l) fun y z => F.s b b y 0 z).toReal
  have hnest : Nested V (around F ψ b) r σ := by
    refine ⟨hlim,fun ε hε => .of_forall fun l => S.free ?_,fun ε hε => .of_forall fun l => S.free ?_⟩
    · filter_upwards [S.shell.same h S.master hb.toUnder S.nonzero l hε] with k hk
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨S.both_top hb.leg k l,ENNReal.ofReal_ne_top⟩) hk
      rwa [ENNReal.toReal_add (S.both_top hb.leg k l) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le] at this
    · filter_upwards [(ENNReal.tendsto_nhds_zero.mp (S.shell.back h hb.leg h₀ l)) _
        (ENNReal.ofReal_pos.mpr hε)] with k hk
      exact ENNReal.toReal_le_of_le_ofReal hε.le hk
  let K := max (max K₁ K₂) K₃
  have hshell : Shells (F.J b b 0) (outer F ψ b) (inner F ψ b b) (around F ψ b) r K := by
    refine ⟨hJ,fun k => ⟨(h₁ k).1,(h₁ k).2.trans
      ((le_max_left ..).trans (le_max_left ..)),(h₂ k).1,(h₂ k).2.trans ((le_max_right ..).trans
        (le_max_left ..))⟩,fun k l => (hs k l).1,fun k l => ENNReal.toReal_nonneg,
      S.around_comm hb.leg,fun k => (ENNReal.toReal_le_of_le_ofReal hK₃ (h₃ k)).trans
        (le_max_right ..),fun T u hu => ?_,fun T u hu a => ?_⟩
    · have := S.form hb.leg hb.leg T u hu
      have he : ∑ k ∈ T, u k*(mass (ψ k) (F.w b 0)).toReal = F.A b 0*∑ k ∈ T, u k*outer F ψ b k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [outer]; field_simp
      rw [he] at this
      refine nonpos_of_mul_nonpos_right (a := F.A b 0^2) ?_ (by positivity)
      linarith only [this]
    · have hm := Mark.sum T h.pos fun k _ => (S.shell.mark k).smul (hu k)
      obtain ⟨g₁,g₂⟩ := double_real T hu S.shell.mark (S.measurable_r hb.leg) (S.side_top hb h₀)
      have := S.timed b _ hb.leg hm g₁ a
      rw [g₂,mass_real T hu S.shell.mark (S.measurable_n hb.leg hb.leg) (S.cross_top hb.leg hb.leg),
        (double_real T hu S.shell.mark (S.measurable_s hb.leg) (S.both_top hb.leg)).2] at this
      have e₁ : ∑ k ∈ T, ∑ l ∈ T, u k*u l*r l k = ∑ k ∈ T, ∑ l ∈ T, u k*u l*r k l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm (u l)]
      simp only [mul_add,Finset.sum_add_distrib,e₁]
      refine this.trans_eq ?_
      simp only [inner,around,r]
      ring
  obtain ⟨e₁,e₂⟩ := hshell.limits S.free hnest hc hn hσ₁
  exact ⟨c,ge_of_tendsto' hc fun k => (h₁ k).1,hc,by rwa [← e₁],by rwa [← e₂]⟩

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
