module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Fact
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Potential
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Target

/-! Growth of the second charge along qualified radii at which the ordinary
field is asymptotically Gaussian with the Newton kernel. This is the
consequence of tensor/apply.md (3) used in summable/strict.md (3) and
summable/tower.md, with a positive constant independent of the ratio. The
three-point function is a positive weakly harmonic function of each ordinary
label, so its average over a ball at `M` times the radius is at least a constant
times `M ^ (-1)` for each label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory Set
open Growth (table triple)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ C₀ : ℝ}

/-- The indicator of the shell. -/
def annulus (a : ℝ) (L r : ℕ) (x : Site) : ℝ := if x ∈ shell a L r then 1 else 0

theorem annulus_nonneg (a : ℝ) (L r : ℕ) (x : Site) : 0 ≤ annulus a L r x := by
  unfold annulus
  split_ifs <;> norm_num

theorem abs_annulus_le (a : ℝ) (L r : ℕ) (x : Site) : |annulus a L r x| ≤ 1 := by
  unfold annulus
  split_ifs <;> norm_num

theorem mem_of_annulus {a : ℝ} {L r : ℕ} {x : Site} (hx : annulus a L r x ≠ 0) :
    x ∈ box (L * r) ∧ a * r ≤ radius x := by
  unfold annulus at hx
  split_ifs at hx with h
  · exact Finset.mem_filter.mp h
  · exact absurd rfl hx

theorem box_subset {q s : ℕ} (h : q ≤ s) : box q ⊆ box s := by
  intro x hx
  rw [Pressure.box_mem_iff] at hx ⊢
  intro l
  have := hx l
  omega

theorem radius_le_norm {r : ℕ} (hr : 0 < r) (x : Site) : (radius x : ℝ) ≤ ‖point r x‖ * r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h := radius_sub x 0
  rw [sub_zero,dist_zero_right] at h
  rw [h,pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  have h1 := abs_apply_le (point r x) l
  rwa [point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hr'] at h1

theorem double_lower (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hS : Separated i j ν ρ C₀) (hA : Average i j ν ρ C₀) (hρ : 0 ≤ ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ → ℕ, IsFlat i j ν ρ C₀ R → ∀ M : ℕ, 1 ≤ M →
      ∀ᶠ n in atTop, c / M * double i j ν (R n) ≤ double i j ν (M * R n) := by
  have p := Growth.profile h hij
  obtain ⟨a,c₀,L₀,ha,hc₀,hA⟩ := hA
  obtain ⟨C,hC,hφ⟩ := exists_potential (a := a) (L := 2 * L₀ + a + 1) ha
    (by have : (0:ℝ) ≤ L₀ := Nat.cast_nonneg _
        linarith)
  refine ⟨c₀ / (2 * C ^ 2 * 279937),by positivity,fun R hF M hM => ?_⟩
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨φ,hφ2,hφc,hφ0,hφ⟩ := hφ M hM'
  obtain ⟨L₁,hL₁⟩ : ∃ L₁ : ℕ, tsupport φ ⊆ Metric.ball 0 L₁ := by
    obtain ⟨b,hb⟩ := hφc.isCompact.isBounded.subset_ball (0 : Space)
    obtain ⟨q,hq⟩ := exists_nat_ge b
    exact ⟨q,hb.trans (Metric.ball_subset_ball hq)⟩
  let L : ℕ := L₁ + L₀ + 2 * M
  have hs : tsupport φ ⊆ Metric.ball 0 (L : ℝ) := hL₁.trans
    (Metric.ball_subset_ball (by exact_mod_cast (by omega : L₁ ≤ L)))
  let δ : ℝ := c₀ / (2 * (1 + C))
  have hδ : 0 < δ := by positivity
  filter_upwards [triple_null h p hS hρ hF hφ2 hφc hφ0 (L := L) (by omega) hs
      (a := min a (1 / 2)) (by positivity) hδ,
    target_triple h p hF hM (L := L) (by omega),hF.tendsto.eventually hA,
    hF.tendsto.eventually_ge_atTop 1] with n h1 h2 h3 hn
  set r := R n
  set B := box (3 * L * r)
  have hr : (0:ℝ) < r := by exact_mod_cast hn
  let W (f g : Site → ℝ) : ℝ := ∑ q ∈ B ×ˢ B, f q.1 * g q.2 * triple i j ν 0 q.1 q.2
  have ht (u v : Site) : 0 ≤ triple i j ν 0 u v := p.nonneg _ _
  set f : Site → ℝ := fun x => laplacian φ (point r x)
  set s := annulus a L₀ r
  set t := target M r
  have hpoint (x : Site) : s x ≤ f x + C / M ^ 2 * t x := by
    have h4 := hφ (point r x)
    have h5 : (if ‖point r x - (M:ℝ) • QuantumFieldTheory.SpinField.OrderedPhase.Newton.axis 0‖ ≤
        M / 4 then (1:ℝ) else 0) = t x := by
      simp only [t,target,IsTarget]
      congr
    rw [h5] at h4
    refine le_trans ?_ h4
    by_cases hx : s x = 0
    · rw [hx]
      split_ifs <;> norm_num
    · obtain ⟨h6,h7⟩ := mem_of_annulus hx
      rw [ite_eq_left]
      · exact (le_abs_self _).trans (abs_annulus_le _ _ _ _)
      · refine ⟨?_,?_⟩
        · exact le_of_mul_le_mul_right (h7.trans (radius_le_norm hn x)) hr
        · linarith [norm_point_le hn h6]
  have hs0 := annulus_nonneg a L₀ r
  have ht0 (x : Site) : 0 ≤ t x := target_nonneg x
  have hmono (g : Site → ℝ) (hg : ∀ x, 0 ≤ g x) : W s g ≤ W f g + C / M ^ 2 * W t g := by
    simp only [W,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have h4 := mul_le_mul_of_nonneg_right (hpoint q.1) (mul_nonneg (hg q.2) (ht q.1 q.2))
    linarith
  have hcomm (f g : Site → ℝ) : W f g = W g f := by
    simp only [W,Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [triple,show ({v,u} : Multiset Site) = {u,v} from Multiset.pair_comm _ _]
    ring
  set X := (r:ℝ) ^ 6 * double i j ν r * axial i j ν r
  have hb := p.double_pos r
  have hax := p.pos r
  have hX : 0 < X := by positivity
  have hm {b : ℝ} {x : Site} (hx : b * r ≤ radius x) (hb : min a (1 / 2) ≤ b) :
      min a (1 / 2) * r ≤ radius x := (mul_le_mul_of_nonneg_right hb hr.le).trans hx
  have hsub {q : ℕ} (hq : q ≤ L) {x : Site} (hx : x ∈ box (q * r)) : x ∈ box (L * r) :=
    box_subset (Nat.mul_le_mul_right _ hq) hx
  have h4 : W f s ≤ δ * X := (le_abs_self _).trans (h1 s (abs_annulus_le _ _ _) fun x hx =>
    ⟨hsub (by omega) (mem_of_annulus hx).1,hm (mem_of_annulus hx).2 (min_le_left _ _)⟩)
  have h5 : W f t ≤ δ * X := (le_abs_self _).trans (h1 t abs_target_le fun x hx => by
    have h6 := isTarget_of_ne hx
    refine ⟨hsub (by omega) (h6.box hn),hm (b := 1 / 2) ?_ (min_le_right _ _)⟩
    refine le_trans ?_ ((le_abs_self _).trans (le_radius x 0))
    refine le_trans ?_ (h6.low hn)
    nlinarith)
  have h6 : c₀ * X ≤ W s s := by
    refine (h3 (hF.record n)).trans ?_
    have h7 : (∑ q ∈ shell a L₀ r ×ˢ shell a L₀ r, triple i j ν 0 q.1 q.2) =
        ∑ q ∈ shell a L₀ r ×ˢ shell a L₀ r, s q.1 * s q.2 * triple i j ν 0 q.1 q.2 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_product] at hq
      simp only [s,annulus,ite_eq_left hq.1,ite_eq_left hq.2,one_mul]
    rw [h7]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product ?_ ?_)
      fun q _ _ => mul_nonneg (mul_nonneg (hs0 _) (hs0 _)) (ht _ _)
    all_goals
      exact fun x hx => box_subset (Nat.mul_le_mul_right _ (by omega)) (Finset.mem_filter.mp hx).1
  have h7 := hmono s hs0
  have h8 := hmono t ht0
  rw [hcomm s t] at h8
  have h9 : W t t ≤ double i j ν (M * r) * (279937 * M ^ 5 * (r ^ 6 * axial i j ν r)) := h2
  set d := C / (M:ℝ) ^ 2
  have hd : 0 < d := by positivity
  have hdC : d ≤ C := div_le_self hC.le (one_le_pow₀ hM')
  have h10 : c₀ / 2 * X ≤ d ^ 2 * W t t := by
    have h11 : c₀ * X ≤ δ * X + d * (δ * X + d * W t t) :=
      h6.trans (h7.trans (add_le_add h4 (mul_le_mul_of_nonneg_left
        (h8.trans (by linarith)) hd.le)))
    have h12 : δ * X + d * (δ * X) ≤ c₀ / 2 * X := by
      have h13 : δ * (1 + C) = c₀ / 2 := by
        unfold δ
        field_simp
      nlinarith [mul_le_mul_of_nonneg_right hdC (by positivity : 0 ≤ δ * X)]
    linarith
  have h11 := h10.trans (mul_le_mul_of_nonneg_left h9 (sq_nonneg d))
  have h12 : d ^ 2 * (double i j ν (M * r) * (279937 * M ^ 5 * (r ^ 6 * axial i j ν r))) =
      (C ^ 2 * 279937 * M * double i j ν (M * r)) * (r ^ 6 * axial i j ν r) := by
    simp only [d]
    field_simp
  rw [h12,show c₀ / 2 * X = c₀ / 2 * double i j ν r * (r ^ 6 * axial i j ν r) by
    simp only [X]; ring] at h11
  have h13 := le_of_mul_le_mul_right h11 (by positivity)
  rw [div_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

/-- The form used in the merging of scales, summable/strict.md (3). -/
theorem double_of_flat (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hS : Separated i j ν ρ C₀) (hA : Average i j ν ρ C₀) (hρ : 0 ≤ ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (m : ℕ → ℕ), StrictMono m →
      (∀ n, IsRecord (double i j ν) ρ C₀ (2 ^ m n)) →
      IsNewtonian i j ν (fun n => 2 ^ m n) → IsWick i j ν (fun n => 2 ^ m n) →
        ∀ᶠ n in atTop, c * 2 ^ (-(k:ℝ)) * double i j ν (2 ^ m n) ≤ double i j ν (2 ^ (m n + k)) := by
  obtain ⟨c,hc,hc'⟩ := double_lower h hij hS hA hρ
  refine ⟨c,hc,fun k m hm hr hK hW => ?_⟩
  have hF : IsFlat i j ν ρ C₀ (fun n => 2 ^ m n) :=
    ⟨(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hm.tendsto_atTop,hr,hK,hW⟩
  filter_upwards [hc' _ hF (2 ^ k) Nat.one_le_two_pow] with n hn
  rw [Real.rpow_neg two_pos.le,Real.rpow_natCast,← div_eq_mul_inv,pow_add,mul_comm (2 ^ m n)]
  exact_mod_cast hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
