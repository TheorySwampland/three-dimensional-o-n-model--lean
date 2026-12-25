module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Side

/-! The Laplacian of a one-sided window annihilates the normalized three-point
function when the other ordinary label is on the side of the double label,
tensor/apply.md. The plane separates the window from both, and the reflected
square of the other factor is bounded by the four separated centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory Set
open Growth (table triple Profile)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → ℕ} {φ : Space → ℝ} {k : Fin 3} {e : ℤ} {a c ρ C₀ : ℝ} {L : ℕ}

theorem le_radius (x : Site) (l : Fin 3) : |(x l : ℝ)| ≤ radius x :=
  (norm_le_pi_norm x l).trans (Nat.le_ceil _)

/-- The height difference bounds the radius. -/
theorem height_le_radius (he : e = 1 ∨ e = -1) (x : Site) (l : Fin 3) :
    ((e * x l : ℤ) : ℝ) ≤ radius x := by
  refine le_trans ?_ (le_radius x l)
  rcases he with rfl | rfl
  · simpa using le_abs_self (x l : ℝ)
  · simpa using neg_le_abs (x l : ℝ)

theorem radius_mirror (k : Fin 3) (e m : ℤ) (x : Site) :
    radius (mirror k e m 0 - mirror k e m x) = radius x := by
  have h (l : Fin 3) : ‖(mirror k e m 0 - mirror k e m x) l‖₊ = ‖x l‖₊ := by
    rw [Pi.sub_apply,mirror_apply,mirror_apply]
    by_cases hl : l = k
    · subst hl
      simp
    · simp [hl]
  rw [radius,radius,← coe_nnNorm,← coe_nnNorm,Pi.nnNorm_def,Pi.nnNorm_def]
  simp only [h]

theorem far_small (h : Threshold.BoundaryState β ν) (p : Profile i j ν)
    (hS : Separated i j ν ρ C₀)
    (hR : Tendsto R atTop atTop) (hrec : ∀ n, IsRecord (double i j ν) ρ C₀ (R n))
    (hK : IsNewtonian i j ν R)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hL : 1 ≤ L)
    (hs : tsupport φ ⊆ Metric.ball 0 L) (he : e = 1 ∨ e = -1)
    (hk : ∀ x ∈ tsupport φ, c ≤ e * x k) (hc0 : 0 < c) (hc1 : c ≤ 1) (ha0 : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) →
      (∀ x, g x ≠ 0 → x ∈ box (L * R n) ∧ 4 * (e * x k) < (⌊c * R n⌋₊ : ℤ) ∧
        a * R n ≤ radius x) →
      |∑ q ∈ box (3 * L * R n) ×ˢ box (3 * L * R n), laplacian φ (point (R n) q.1) * g q.2 *
        triple i j ν 0 q.1 q.2| ≤ ε * ((R n)^6 * double i j ν (R n) * axial i j ν (R n)) := by
  obtain ⟨K,hK1,hKb⟩ := exists_bound hφ hc
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hL3 : 1 ≤ 3 * L := by omega
  have hs3 : tsupport φ ⊆ Metric.ball 0 ((3 * L : ℕ) : ℝ) :=
    hs.trans (Metric.ball_subset_ball (by exact_mod_cast (by omega : L ≤ 3 * L)))
  obtain ⟨C,hC⟩ := hS (min a (c / 4)) (by positivity)
  let D : ℝ := (27 * ((3 * L : ℕ) : ℝ) ^ 3) ^ 2 * max C 0
  have hD : 0 ≤ D := by positivity
  let δ : ℝ := ε ^ 2 / (D + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [hR.eventually hC,pairing_small p hK hR hφ hc hL3 hs3 he hk hc0 hK0.le hδ,
    hR.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hR |>.eventually_ge_atTop (16 / c)]
    with n h1 h2 hn h16 g hg hgs
  set r := R n
  set T := ⌊c * r⌋₊
  have hr : (0:ℝ) < r := by exact_mod_cast hn
  have h16' : 16 ≤ c * r := by
    have : 16 / c ≤ (r:ℝ) := h16
    rwa [div_le_iff₀' hc0] at this
  have hT : (T:ℝ) ≤ c * r := Nat.floor_le (by positivity)
  have hT' : c * r < T + 1 := Nat.lt_floor_add_one _
  have hTr : T ≤ r := by exact_mod_cast hT.trans (mul_le_of_le_one_left hr.le hc1)
  have hmL : T ≤ L * r := hTr.trans (Nat.le_mul_of_pos_left _ hL)
  set B := box (3 * L * r)
  set f : Site → ℝ := fun x => laplacian φ (point r x)
  set θ := mirror k e ((T : ℕ) : ℤ)
  have hθ : Function.Involutive θ := mirror_involutive _ _ _
  have hB {x : Site} (hx : x ∈ box (L * r)) : x ∈ B ∧ θ x ∈ B := by
    have := mirror_box (k := k) he hmL hx
    rwa [← mul_assoc] at this
  have hf0 (x : Site) (hx : f x ≠ 0) : (T:ℤ) ≤ e * x k ∧ x ∈ box (L * r) := by
    obtain ⟨h4,h5⟩ := laplacian_support hn hs hk hx
    exact ⟨by exact_mod_cast hT.trans h4,h5⟩
  have hh (x : Site) : e * θ x k = (T : ℤ) - e * x k := mirror_height he x
  have hsq := triple_sq_le_split (i := i) (j := j) (ν := ν) (B := B) (f := f) (g := g) (k := k)
    (e := e) (m := (T : ℤ)) (Growth.reflected h).1 he (Int.natCast_nonneg _)
    (fun x hx => ⟨by have := (hf0 x hx).1; omega,hB (hf0 x hx).2⟩)
    (fun x hx => ⟨by have := (hgs x hx).2.1; omega,hB (hgs x hx).1⟩)
  have h4 := h2 (f ∘ θ) (fun _ => hKb _) fun x hx => by
    have h4 := (hf0 _ hx).1
    have h5 := hh x
    omega
  set α := axial i j ν r
  set b := double i j ν r
  have hα : 0 < α := p.pos _
  have hb : 0 < b := p.double_pos _
  have hm : min a (c / 4) * (r:ℝ) ≤ c * r / 4 := by nlinarith [min_le_right a (c / 4)]
  have hma : min a (c / 4) * (r:ℝ) ≤ a * r := by nlinarith [min_le_left a (c / 4)]
  have hterm (q : Site × Site) : |g q.1 * (g ∘ θ) q.2 * table i j ν {0,0,q.2} {θ 0,θ 0,q.1}| ≤
      max C 0 * (b ^ 2 * α) := by
    by_cases h5 : g q.1 = 0
    · rw [h5,zero_mul,zero_mul,abs_zero]
      positivity
    by_cases h6 : (g ∘ θ) q.2 = 0
    · rw [h6,mul_zero,zero_mul,abs_zero]
      positivity
    obtain ⟨_,h7,h8⟩ := hgs _ h5
    obtain ⟨_,h9,h10⟩ := hgs _ h6
    have hy := hh 0
    have hv := hh q.2
    have hge {z : Site} (hz : (T:ℤ) ≤ 2 * (e * z k)) : min a (c / 4) * r ≤ radius z := by
      refine le_trans ?_ (height_le_radius he z k)
      have : (T:ℝ) ≤ 2 * ((e * z k : ℤ) : ℝ) := by exact_mod_cast hz
      linarith
    have hneg {z : Site} (hz : (T:ℤ) ≤ 2 * (-e * z k)) : min a (c / 4) * r ≤ radius z := by
      refine le_trans ?_ (height_le_radius (e := -e) (by omega) z k)
      have : (T:ℝ) ≤ 2 * ((-e * z k : ℤ) : ℝ) := by exact_mod_cast hz
      linarith
    have h11 := h1 (hrec n) (θ 0) q.1 q.2
      (hge (by simp only [Pi.zero_apply,mul_zero] at hy; omega)) (hma.trans h8)
      (hge (by omega))
      (hge (by
        simp only [Pi.zero_apply,mul_zero] at hy
        rw [Pi.sub_apply,mul_sub]
        omega))
      (by
        rw [← hθ q.2]
        simp only [θ]
        rw [radius_mirror]
        exact hma.trans h10)
      (hneg (by
        rw [Pi.sub_apply,mul_sub,neg_mul,neg_mul]
        omega))
    rw [abs_mul,abs_mul,abs_of_nonneg (p.nonneg _ _)]
    calc _ ≤ 1 * 1 * (C * (b ^ 2 * α)) := by
          gcongr
          · exact p.nonneg _ _
          · exact hg _
          · exact hg _
      _ ≤ _ := by
        rw [one_mul,one_mul]
        gcongr
        exact le_max_left _ _
  have hV := (Finset.abs_sum_le_sum_abs (fun q : Site × Site =>
    g q.1 * (g ∘ θ) q.2 * table i j ν {0,0,q.2} {θ 0,θ 0,q.1}) (B ×ˢ B)).trans
      (Finset.sum_le_sum fun q _ => hterm q)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul] at hV
  have hcard := card_box_le hL3 hn
  have hV' := hV.trans (show _ ≤ D * (r ^ 6 * b ^ 2 * α) from by
    calc _ ≤ (27 * ((3 * L : ℕ) : ℝ) ^ 3 * r ^ 3 * (27 * ((3 * L : ℕ) : ℝ) ^ 3 * r ^ 3)) *
          (max C 0 * (b ^ 2 * α)) := by gcongr
      _ = _ := by unfold D; ring)
  have hP : (∑ q ∈ B ×ˢ B, f q.1 * (f ∘ θ) q.2 * table i j ν {q.1} {q.2}) =
      pairing i j ν B f (f ∘ θ) := by
    simp only [Finset.sum_product,pairing,p.one]
  rw [hP] at hsq
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine hsq.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  refine (mul_le_mul hV' h4 (abs_nonneg _) (by positivity)).trans ?_
  have h18 : D * δ ≤ ε ^ 2 := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε]
  calc _ = D * δ * (r ^ 6 * b * α) ^ 2 := by ring
    _ ≤ ε ^ 2 * (r ^ 6 * b * α) ^ 2 := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
