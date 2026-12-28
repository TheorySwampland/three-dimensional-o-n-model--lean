module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Passage
import Mathlib.Tactic.FieldSimp

/-! Pairwise avoidance in expectation suffices. No single plan is
required to block every bridge simultaneously. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum betaChi)
open Ramp (Panel)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H N M D C ν P Q : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {L R Y : Panel}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}

def cost (C D M : ℝ) (m : ℕ) :=
  512 * expense C m ^ 2 * (M * D^2)^2

def loss (C D M : ℝ) (m : ℕ) (H P Q : ℝ) :=
  cost C D M m * (H^25 * 125^2 * P + 2 * (125 + 4500 * Q)^2 / H)

theorem cancel_volume (hp : 0 ≤ P) (hh : 1 ≤ H)
    {z : ℝ} (hb : z ≤ (125 * (r:ℝ)^3)^2 * P) :
    2 * coefficient C D M m r * (H^25 * z + 2 * ((125 + 4500 * Q) * (r:ℝ)^3)^2 / H)
      ≤ loss C D M m H P Q := by
  have he := (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
  let T := (125 + 4500 * Q)
  let Z := H^25 * 125^2 * P + 2 * T^2 / H
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hd : (r:ℝ)^3 ≤ ((r:ℝ)+1)^3 :=
    pow_le_pow_left₀ he (le_add_of_nonneg_right zero_le_one) _
  have hu' : H^25 * z + 2 * (T * (r:ℝ)^3)^2 / H ≤
      Z * (((r:ℝ)+1)^3)^2 := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) hz)
    unfold Z
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hu' (mul_nonneg (by norm_num)
    (coefficient_nonneg C D M m r))).trans_eq ?_
  change 2 * coefficient C D M m r * (Z * _) = cost C D M m * Z
  unfold coefficient cost
  field_simp
  ring

/-- Expected total normalized avoidance suffices even when some
individual pairs see no attenuation. -/
theorem sampled_total (C D M : ℝ) (m r : ℕ) (H Q : ℝ)
    {F : Ω → Site → Site → ℝ} {U V : Finset Site} {P : ℝ} (hh : 1 ≤ H) (hp : 0 ≤ P)
    (h₂ : Integrable (fun t => ∑ x ∈ U, ∑ y ∈ V, F t x y) ρ.toMeasure)
    (ha : (∫ t, ∑ x ∈ U, ∑ y ∈ V, F t x y ∂ρ.toMeasure) ≤
      (125 * (r:ℝ)^3)^2 * P)
    {f : Ω → ℝ} (hf : Integrable f ρ.toMeasure)
    (hb : ∀ t, f t ≤ control C D M m r H Q U V (F t)) :
    (∫ t, f t ∂ρ.toMeasure) ≤ loss C D M m H P Q := by
  let b := 2 * coefficient C D M m r
  let e := 2 * ((125 + 4500 * Q) * (r:ℝ)^3)^2 / H
  have h₃ : Integrable (fun t => b * (H^25 *
      (∑ x ∈ U, ∑ y ∈ V, F t x y) + e)) ρ.toMeasure :=
    ((h₂.const_mul _).add (integrable_const _)).const_mul _
  refine (integral_mono hf h₃ hb).trans ?_
  rw [integral_const_mul,integral_add (h₂.const_mul _) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  exact cancel_volume hp hh ha

/-- Expected avoidance of every individual bridge, before any
selection of a plan or any reveal of a white reading. -/
structure Plan (μ : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ProbabilityMeasure Ω)
    (U V : Finset Site) (S : Ω → Finset Site) (Q P : ℝ) : Prop where
  cover : ∀ t, ∃ K : Finset (Site × Site), S t = K.biUnion rect ∧ (K.card : ℝ) ≤ Q
  finite : ∀ x ∈ U, ∀ y ∈ V, Integrable (fun t => avoidance μ (S t) x y) ρ.toMeasure
  avoid : ∀ x ∈ U, ∀ y ∈ V, (∫ t, avoidance μ (S t) x y ∂ρ.toMeasure) ≤ P

theorem sampled (C D M : ℝ) (m : ℕ) (hr : 1 ≤ r) (hh : 1 ≤ H) (hp : 0 ≤ P)
    (hu : U ⊆ move c (box (2*r))) (hv : V ⊆ move c (box (2*r)))
    {S : Ω → Finset Site} (w : Plan μ ρ U V S Q P) {f : Ω → ℝ} (hf : Integrable f ρ.toMeasure)
    (hb : ∀ t, f t ≤ control C D M m r H Q U V (avoidance μ (S t))) :
    (∫ t, f t ∂ρ.toMeasure) ≤ loss C D M m H P Q := by
  have h₁ (x) (hx : x ∈ U) : Integrable
      (fun t => ∑ y ∈ V, avoidance μ (S t) x y) ρ.toMeasure :=
    integrable_finsetSum _ (w.finite x hx)
  have h₂ : Integrable (fun t => ∑ x ∈ U, ∑ y ∈ V, avoidance μ (S t) x y) ρ.toMeasure :=
    integrable_finsetSum _ h₁
  refine sampled_total C D M m r H Q (F := fun t => avoidance μ (S t))
    (U := U) (V := V) hh hp h₂ ?_ hf hb
  rw [integral_finsetSum _ h₁]
  have hc := site_count hr hu
  have hd := site_count hr hv
  refine le_trans (b := ∑ _x ∈ U, ∑ _y ∈ V, P) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    rw [integral_finsetSum _ (w.finite x hx)]
    exact sum_le_sum (w.avoid x hx)
  simp only [sum_const,nsmul_eq_mul]
  rw [← mul_assoc, sq (125 * _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc hd (by positivity) (by positivity)) hp

theorem control_mono {F G : Site → Site → ℝ} (hh : 1 ≤ H)
    (h : ∀ x ∈ U, ∀ y ∈ V, F x y ≤ G x y) :
    control C D M m r H Q U V F ≤ control C D M m r H Q U V G :=
  mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun x hx => sum_le_sum (h x hx))) (by positivity)) le_rfl)
    (mul_nonneg (by norm_num) (coefficient_nonneg ..))

omit [MeasurableSpace Ω] in
theorem common_volume (hμ : IsFreeBoundaryState betaChi μ) (hh : 1 ≤ H)
    {S : Ω → Finset Site} {W : Finset Site} (hs : ∀ t, S t ⊆ W)
    {f : Ω → ℝ} (hb : ∀ t, ∀ y < f t, ∀ᶠ Λ in atTop,
      y < control C D M m r H Q U V (fun x z => miss μ (S t) x z Λ))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ Λ in atTop, ∀ t, f t - δ ≤
      control C D M m r H Q U V (fun x z => miss μ (S t) x z Λ) := by
  let g (A Λ) := control C D M m r H Q U V (fun x z => miss μ A x z Λ)
  have hlo (A) : atTop.IsBoundedUnder (· ≥ ·) (g A) :=
    ⟨control C D M m r H Q U V (fun _ _ => 0), eventually_map.mpr <|
      Eventually.of_forall fun Λ => control_mono hh fun x _ z _ => (miss_bounds hμ A x z Λ).1⟩
  have hhi (A) : atTop.IsBoundedUnder (· ≤ ·) (g A) :=
    ⟨control C D M m r H Q U V (fun _ _ => 1), eventually_map.mpr <|
      Eventually.of_forall fun Λ => control_mono hh fun x _ z _ => (miss_bounds hμ A x z Λ).2⟩
  have hv (t) : f t ≤ liminf (g (S t)) atTop :=
    (le_liminf_iff (hhi _).isCoboundedUnder_ge (hlo _)).mpr (hb t)
  have he (A : ↥W.powerset) : ∀ᶠ Λ in atTop,
      liminf (g A.val) atTop - δ < g A.val Λ :=
    eventually_lt_of_lt_liminf (sub_lt_self _ hd) (hlo _)
  filter_upwards [eventually_all.mpr he] with Λ hΛ t
  exact (sub_le_sub (hv t) le_rfl).trans (hΛ ⟨S t,mem_powerset.mpr (hs t)⟩).le

def totalMiss (μ : ProbabilityMeasure (SpinConfiguration 2)) (U V S Λ : Finset Site) :=
  ∑ x ∈ U, ∑ y ∈ V, miss μ S x y Λ

/-- The avoidance hypothesis at a single finite radius. -/
structure Mean (μ : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ProbabilityMeasure Ω)
    (U V : Finset Site) (S : Ω → Finset Site) (Λ : Finset Site) (r : ℕ) (P : ℝ) : Prop where
  finite : Integrable (fun t => totalMiss μ U V (S t) Λ) ρ.toMeasure
  bound : (∫ t, totalMiss μ U V (S t) Λ ∂ρ.toMeasure) ≤ (125 * (r:ℝ)^3)^2 * P

theorem Mean.of_pairs (hr : 1 ≤ r) (hp : 0 ≤ P)
    (hu : U ⊆ move c (box (2*r))) (hv : V ⊆ move c (box (2*r)))
    {S : Ω → Finset Site}
    (hi : ∀ x ∈ U, ∀ y ∈ V, Integrable (fun t => miss μ (S t) x y Λ) ρ.toMeasure)
    (hb : ∀ x ∈ U, ∀ y ∈ V, (∫ t, miss μ (S t) x y Λ ∂ρ.toMeasure) ≤ P) :
    Mean μ ρ U V S Λ r P := by
  have h (x) (hx : x ∈ U) : Integrable
      (fun t => ∑ y ∈ V, miss μ (S t) x y Λ) ρ.toMeasure :=
    integrable_finsetSum _ (hi x hx)
  refine ⟨integrable_finsetSum _ h,?_⟩
  unfold totalMiss
  rw [integral_finsetSum _ h]
  refine le_trans (b := ∑ _x ∈ U, ∑ _y ∈ V, P) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    rw [integral_finsetSum _ (hi x hx)]
    exact sum_le_sum (hb x hx)
  simp only [sum_const,nsmul_eq_mul]
  rw [← mul_assoc, sq (125 * _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (site_count hr hu) (site_count hr hv) (by positivity) (by positivity)) hp

theorem sampled_miss (C D M : ℝ) (m : ℕ) (hh : 1 ≤ H) (hp : 0 ≤ P)
    {S : Ω → Finset Site} (w : Mean μ ρ U V S Λ r P) {f : Ω → ℝ}
    (hf : Integrable f ρ.toMeasure)
    (hb : ∀ t, f t ≤ control C D M m r H Q U V (fun x y => miss μ (S t) x y Λ)) :
    (∫ t, f t ∂ρ.toMeasure) ≤ loss C D M m H P Q :=
  sampled_total C D M m r H Q (F := fun t x y => miss μ (S t) x y Λ)
    (U := U) (V := V) hh hp w.finite w.bound hf hb

theorem sampled_limit (hμ : IsFreeBoundaryState betaChi μ) (C D M : ℝ) (m : ℕ)
    (hh : 1 ≤ H) (hp : 0 ≤ P) {W : Finset Site} {S : Ω → Finset Site}
    (hs : ∀ t, S t ⊆ W) (w : ∃ᶠ Λ in atTop, Mean μ ρ U V S Λ r P)
    {f : Ω → ℝ} (hf : Integrable f ρ.toMeasure)
    (hb : ∀ t, ∀ y < f t, ∀ᶠ Λ in atTop,
      y < control C D M m r H Q U V (fun x z => miss μ (S t) x z Λ)) :
    (∫ t, f t ∂ρ.toMeasure) ≤ loss C D M m H P Q := by
  by_contra! hu
  let δ := ((∫ t, f t ∂ρ.toMeasure) - loss C D M m H P Q) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hu)
  obtain ⟨Λ,hΛ,he⟩ := (w.and_eventually (common_volume hμ hh hs hb hd)).exists
  have hi : Integrable (fun t => f t - δ) ρ.toMeasure := hf.sub (integrable_const δ)
  have hm := sampled_miss C D M m hh hp hΛ hi he
  rw [integral_sub hf (integrable_const δ),integral_const,probReal_univ,one_smul] at hm
  unfold δ at hm
  linarith only [hm,hu]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
