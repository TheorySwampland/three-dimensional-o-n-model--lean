module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Fan

/-! The quadratic form of item 9 of decay-vanish.md, section four, has a real part which is not
negative in the limit, at the coefficients of `Fan`. The inequality of the half plane is divided
by the square of the product of the leading coefficients, whose inverse is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L M m : ℕ}
  {p : Space} {q : Fin m → Space} {r : ℝ}

theorem Tame.conj {f : ℝ × ℕ → ℂ} (h : Tame f) : Tame fun x => conj (f x) :=
  Asymptotics.IsBigO.of_norm_left ((Asymptotics.IsBigO.norm_left h).congr_left fun x =>
    (RCLike.norm_conj (f x)).symm)

theorem scale_bound (hp : Positive i j ν) (c : ℂ) (l : List (Space × ℂ)) :
    Tame fun x => scale (c * coefficient i j ν x.2) l := by
  induction l with
  | nil =>
    simp only [scale,List.map_nil,List.prod_nil]
    exact const_tame _
  | cons v l ih =>
    simp only [scale_cons]
    exact (((const_tame c).mul (coefficient_tame hp).ofReal).mul (const_tame _)).mul ih

variable (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (H : Rule i j ν)

include h hij H in
theorem fan_bound (hr : 0 < r) (hg : Generic r p q) (hp : ‖p‖ + r < L) (hq : ∀ k, ‖q k‖ + r < L)
    (hM : 1 < M) {c : ℝ} (hc : c = 1 - 1 / M) {η : ℝ} (hη : 0 < η) (ω : Fin m → ℝ) {ζ : ℝ}
    (hζ : 0 < ζ) : ∀ᶠ x in near, -ζ ≤ (upper i j ν L ((c * coefficient i j ν x.2 : ℝ) : ℂ)
      ⟨η,-(2 / c) * ∑ k, ω k * ‖p - q k‖⁻¹⟩ p
        (List.ofFn fun k => (q k,(⟨η,ω k⟩ : ℂ)⁻¹)) x).re := by
  have hM' : (1:ℝ) < M := by exact_mod_cast hM
  have hc0 : 0 < c := by
    rw [hc,sub_pos,div_lt_one (by linarith)]
    exact hM'
  have hcc : (1 - 1 / (M : ℂ)) = (c : ℂ) := by
    rw [hc]
    push_cast
    rfl
  let b : ℂ := ⟨η,-(2 / c) * ∑ k, ω k * ‖p - q k‖⁻¹⟩
  let l : List (Space × ℂ) := List.ofFn fun k => (q k,(⟨η,ω k⟩ : ℂ)⁻¹)
  have hl : ∀ v ∈ l, v.2 ≠ 0 ∧ 0 ≤ v.2.re := fun v hv => by
    obtain ⟨k,rfl⟩ := (List.mem_ofFn' _ _).mp hv
    refine ⟨inv_ne_zero fun h0 => hη.ne' (congrArg Complex.re h0),?_⟩
    rw [Complex.inv_re]
    exact div_nonneg hη.le (Complex.normSq_nonneg _)
  have hG (κ : Kind) := good_fan (L := L) (M := M) hg (by linarith) (fun k => by linarith [hq k])
    (fun k => (⟨η,ω k⟩ : ℂ)⁻¹) b κ
  have h1 := fan_double h hij H hM (fun v hv => (hl v hv).1) (hG (.double true))
  have h2 := fan_single h hij H hM (fun v hv => (hl v hv).1) (hG (.single true))
  have h3 := mul_small (scale_bound H.positive (c : ℂ) l) (lower_limit H hr hg hp hq hc0.ne' η ω)
  let g : ℝ := η * (1 + 2 / c * ∑ k, ‖p - q k‖⁻¹)
  have hg0 : 0 < g := by
    have : 0 ≤ ∑ k, ‖p - q k‖⁻¹ := Finset.sum_nonneg fun k _ => by positivity
    positivity
  simp only [hcc] at h1 h2
  let s (x : ℝ × ℕ) := scale ((c : ℂ) * coefficient i j ν x.2) l
  let U (x : ℝ × ℕ) := upper i j ν L ((c : ℂ) * coefficient i j ν x.2) b p l x
  let P := gen i j ν L (fan M p b l) (⟨p,0,.double true⟩ :: poles l)
  let Q := gen i j ν L (fan M p b l) (⟨p,0,.single true⟩ :: poles l)
  have h4 : Tendsto (fun x => Q x - s x * (g : ℂ)) near (𝓝 0) := by
    have h5 := h2.add h3
    rw [add_zero] at h5
    refine h5.congr fun x => ?_
    simp only [Q,s,g,l,b]
    ring
  have h5 : Tame fun x => s x * U x := by
    refine Tame.of_sub (g := P) ?_ (gen_tame H (hG _))
    have h6 := h1.neg
    rw [neg_zero] at h6
    exact h6.congr fun x => neg_sub _ _
  have h6 := small_conj (f := P) (g := Q) h1 h4 h5 (gen_tame H (hG _))
  have h7 := scale_tame H.positive (Complex.ofReal_ne_zero.mpr hc0.ne') l
  have h8 := (Complex.continuous_re.tendsto 0).comp (mul_small (h7.mul h7.conj) h6)
  rw [Complex.zero_re] at h8
  obtain ⟨α₀,α₁,hα,h9⟩ := H.positive
  filter_upwards [h8.eventually (gt_mem_nhds (mul_pos hζ hg0)),near_pos,near_snd.eventually h9]
    with x g1 g2 g3
  have g4 : s x ≠ 0 := by
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨v,hv,h10⟩ := List.mem_map.mp h0
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc0.ne')
      (Complex.ofReal_ne_zero.mpr (hα.trans_le g3.1).ne')) (pow_ne_zero 2 (hl v hv).1) h10
  have g5 : 0 ≤ (P x * conj (Q x)).re := by
    refine gen_double h hij g2 (fun y hy => ?_) fun u hu => ?_
    · obtain ⟨v,-,rfl⟩ := List.mem_map.mp hy
      trivial
    · have hd {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (z / M).re := by
        rw [Complex.div_natCast_re]
        positivity
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
        refine ⟨⟨_,rfl⟩,?_⟩
        dsimp only
        rw [(ladder_mem hw).1]
        exact hd hη.le
      · obtain ⟨-,h10,v,hv,-,h11⟩ := tower_mem hu
        rw [h11]
        exact ⟨h10,hd (hl v hv).2⟩
  have g6 : (s x)⁻¹ * conj ((s x)⁻¹) * (P x * conj (Q x) - s x * U x * conj (s x * (g : ℂ))) =
      ((Complex.normSq (s x)⁻¹ : ℝ) : ℂ) * (P x * conj (Q x)) - (g : ℂ) * U x := by
    have g7 : conj (s x) ≠ 0 := (map_ne_zero _).mpr g4
    rw [← Complex.mul_conj,map_mul,Complex.conj_ofReal,map_inv₀]
    field_simp
  have g8 : ((s x)⁻¹ * conj ((s x)⁻¹) *
      (P x * conj (Q x) - s x * U x * conj (s x * (g : ℂ)))).re < ζ * g := g1
  rw [g6,Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at g8
  have g9 := mul_nonneg (Complex.normSq_nonneg (s x)⁻¹) g5
  have g10 : -ζ ≤ (U x).re := by
    by_contra! g11
    nlinarith
  rw [Complex.ofReal_mul]
  exact g10

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
