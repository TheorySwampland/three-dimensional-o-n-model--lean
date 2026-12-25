module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Pairing

/-! The Laplacian of a one-sided window annihilates the normalized three-point
function when the other ordinary label is on the same side, tensor/apply.md. The plane
separates both ordinary labels from the double label, so only the Wick value
of the four ordinary labels is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory Set
open Growth (table triple Profile)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)

open QFTInfra.LatticeMaximalCorrelation (signedPermutation)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → ℕ} {φ : Space → ℝ} {k : Fin 3} {e : ℤ} {c ρ C₀ : ℝ} {L : ℕ}

theorem mirror_box (he : e = 1 ∨ e = -1) {q m : ℕ} (hm : m ≤ q) {x : Site} (hx : x ∈ box q) :
    x ∈ box (3 * q) ∧ mirror k e m x ∈ box (3 * q) := by
  rw [Pressure.box_mem_iff] at hx
  simp only [Pressure.box_mem_iff,mirror_apply]
  refine ⟨fun l => ?_,fun l => ?_⟩
  · have := hx l
    push_cast
    omega
  · have h1 := hx l
    have h2 := hx k
    push_cast
    split_ifs <;> rcases he with rfl | rfl <;> omega

theorem charge_mirror (h : Threshold.BoundaryState β ν) (p : Profile i j ν)
    (he : e = 1 ∨ e = -1) (m : ℕ) :
    charge i j 2 ν (mirror k e m 0) = double i j ν m ^ 2 := by
  have h1 := Growth.table_symm (i := i) (j := j) h (Equiv.swap 0 k) (ε := fun _ => e)
    (fun _ => he) {0,0} {axis m,axis m}
  have h2 : signedPermutation (Equiv.swap 0 k) (fun _ => e) (axis m) = mirror k e m 0 := by
    funext l
    rw [mirror_apply]
    simp only [signedPermutation,axis,Pi.zero_apply,sub_zero,Pi.single_apply]
    by_cases hl : l = k
    · simp [hl]
    · have : Equiv.swap 0 k l ≠ 0 := fun h0 => hl (by
        have h4 := congrArg (Equiv.swap 0 k) h0
        rwa [Equiv.swap_apply_self,Equiv.swap_apply_left] at h4)
      simp [hl,this]
  have h3 : signedPermutation (Equiv.swap 0 k) (fun _ => e) (0 : Site) = 0 := by
    funext l
    simp [signedPermutation]
  simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,h2,h3] at h1
  simp only [← Multiset.insert_eq_cons,p.two,sub_zero] at h1
  rw [h1,double,Real.sq_sqrt]
  have := p.nonneg {0,0} {axis m,axis m}
  rwa [p.two,sub_zero] at this

/-- The support of the window of a one-sided Laplacian. -/
theorem laplacian_support {r : ℕ} (hr : 0 < r) (hs : tsupport φ ⊆ Metric.ball 0 L)
    (hk : ∀ x ∈ tsupport φ, c ≤ e * x k) {x : Site} (hx : laplacian φ (point r x) ≠ 0) :
    c * r ≤ e * x k ∧ x ∈ box (L * r) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h1 : point r x ∈ tsupport φ := by
    by_contra h
    exact hx (laplacian_eq_zero h)
  constructor
  · have h2 := hk _ h1
    rwa [point_apply,← mul_div_assoc,le_div_iff₀ hr'] at h2
  · rw [Pressure.box_mem_iff]
    intro l
    have h2 := (abs_apply_le (point r x) l).trans (mem_ball_zero_iff.mp (hs h1)).le
    rw [point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hr',abs_le] at h2
    exact ⟨by exact_mod_cast h2.1,by exact_mod_cast h2.2⟩

theorem near_small (h : Threshold.BoundaryState β ν) (p : Profile i j ν) (hρ : 0 ≤ ρ)
    (hR : Tendsto R atTop atTop) (hrec : ∀ n, IsRecord (double i j ν) ρ C₀ (R n))
    (hK : IsNewtonian i j ν R) (hW : IsWick i j ν R)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hL : 1 ≤ L)
    (hs : tsupport φ ⊆ Metric.ball 0 L) (he : e = 1 ∨ e = -1)
    (hk : ∀ x ∈ tsupport φ, c ≤ e * x k) (hc0 : 0 < c) (hc1 : c ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) →
      (∀ x, g x ≠ 0 → x ∈ box (L * R n) ∧ (⌊c * R n⌋₊ : ℤ) ≤ 4 * (e * x k)) →
      |∑ q ∈ box (3 * L * R n) ×ˢ box (3 * L * R n), laplacian φ (point (R n) q.1) * g q.2 *
        triple i j ν 0 q.1 q.2| ≤ ε * ((R n)^6 * double i j ν (R n) * axial i j ν (R n)) := by
  obtain ⟨K,hK1,hKb⟩ := exists_bound hφ hc
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hL3 : 1 ≤ 3 * L := by omega
  have hs3 : tsupport φ ⊆ Metric.ball 0 ((3 * L : ℕ) : ℝ) :=
    hs.trans (Metric.ball_subset_ball (by exact_mod_cast (by omega : L ≤ 3 * L)))
  have hc8 : 0 < c / 8 := by positivity
  obtain ⟨A,hA0,hA⟩ := pairing_bounded p hK hR hL3 he hc8 k hK0.le
  let D : ℝ := |C₀| * (8 / c) ^ ρ
  have hD : 0 ≤ D := by positivity
  let η : ℝ := ε ^ 2 / (D ^ 2 + 1)
  have hη : 0 < η := by positivity
  let δ : ℝ := η / (3 * (A + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [hA,pairing_small p hK hR hφ hc hL3 hs3 he hk hc0 hK0.le hδ,
    wick_small hW (3 * L) hK0 (by positivity : 0 < η / 3),hR.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hR |>.eventually_ge_atTop (16 / c)]
    with n h1 h2 h3 hn h16 g hg hgs
  set r := R n
  set T := ⌊c * r⌋₊
  have hr : (0:ℝ) < r := by exact_mod_cast hn
  have h16' : 16 ≤ c * r := by
    have : 16 / c ≤ (r:ℝ) := h16
    rwa [div_le_iff₀' hc0] at this
  have hT : (T:ℝ) ≤ c * r := Nat.floor_le (by positivity)
  have hT' : c * r < T + 1 := Nat.lt_floor_add_one _
  have hTr : T ≤ r := by exact_mod_cast hT.trans (mul_le_of_le_one_left hr.le hc1)
  have hT16 : 16 ≤ T := Nat.le_floor (by exact_mod_cast h16')
  have hmL : T / 4 ≤ L * r := (Nat.div_le_self _ _).trans (hTr.trans (Nat.le_mul_of_pos_left _ hL))
  set B := box (3 * L * r)
  set f : Site → ℝ := fun x => laplacian φ (point r x)
  set θ := mirror k e ((T / 4 : ℕ) : ℤ)
  have hθ : Function.Involutive θ := mirror_involutive _ _ _
  have hB {x : Site} (hx : x ∈ box (L * r)) : x ∈ B ∧ θ x ∈ B := by
    have := mirror_box (k := k) he hmL hx
    rwa [← mul_assoc] at this
  have hf0 (x : Site) (hx : f x ≠ 0) : (T:ℤ) ≤ e * x k ∧ x ∈ box (L * r) := by
    obtain ⟨h4,h5⟩ := laplacian_support hn hs hk hx
    exact ⟨by exact_mod_cast hT.trans h4,h5⟩
  have hh (x : Site) : e * θ x k = ((T / 4 : ℕ) : ℤ) - e * x k := mirror_height he x
  have hsq := triple_sq_le (i := i) (j := j) (ν := ν) (B := B) (f := f) (g := g) (k := k) (e := e)
    (m := ((T / 4 : ℕ) : ℤ)) (Growth.reflected h).1 he (Int.natCast_nonneg _)
    (fun x hx => ⟨by have := (hf0 x hx).1; omega,hB (hf0 x hx).2⟩)
    (fun x hx => ⟨by have := (hgs x hx).2; omega,hB (hgs x hx).1⟩)
  rw [charge_mirror h p he,four_split] at hsq
  have hgK (x : Site) : |g x| ≤ K := (hg x).trans hK1
  have hw := h3 f g (f ∘ θ) (g ∘ θ) (fun _ => hKb _) hgK (fun _ => hKb _) (fun _ => hgK _)
  have hfθ (x : Site) (hx : (f ∘ θ) x ≠ 0) : e * x k ≤ 0 := by
    have h4 := (hf0 _ hx).1
    have h5 := hh x
    omega
  have hgθ (x : Site) (hx : (g ∘ θ) x ≠ 0) : e * x k ≤ 0 := by
    have h4 := (hgs _ hx).2
    have h5 := hh x
    omega
  have hgl (x : Site) (hx : g x ≠ 0) : c / 8 * r ≤ e * x k := by
    have h4 : (T:ℝ) ≤ 4 * (e * x k) := by exact_mod_cast (hgs x hx).2
    linarith
  have h4 := h2 (f ∘ θ) (fun _ => hKb _) hfθ
  have h5 := h2 (g ∘ θ) (fun _ => hgK _) hgθ
  have h6 := h1 g (g ∘ θ) hgK (fun _ => hgK _) hgl hgθ
  have h7 := h1 g (f ∘ θ) hgK (fun _ => hKb _) hgl hfθ
  set a := axial i j ν r
  set b := double i j ν r
  have ha : 0 < a := p.pos _
  have hb : 0 < b := p.double_pos _
  set X := (r:ℝ) ^ 6 * a
  have hX : 0 < X := by positivity
  have h8 : |pairing i j ν B f (f ∘ θ) * pairing i j ν B g (g ∘ θ)| ≤ η / 3 * X ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul h4 h6 (abs_nonneg _) (by positivity)).trans ?_
    have : δ * A ≤ η / 3 := by
      unfold δ
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg X)]
  have h9 : |pairing i j ν B f (g ∘ θ) * pairing i j ν B g (f ∘ θ)| ≤ η / 3 * X ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul h5 h7 (abs_nonneg _) (by positivity)).trans ?_
    have : δ * A ≤ η / 3 := by
      unfold δ
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg X)]
  have hd : double i j ν (T / 4) ≤ D * b := by
    have hl : 1 ≤ T / 4 := by omega
    have h10 := hrec n (T / 4) hl ((Nat.div_le_self _ _).trans hTr)
    have hl' : (0:ℝ) < ((T / 4 : ℕ) : ℝ) := by exact_mod_cast hl
    have h11 : (T:ℝ) ≤ 4 * ((T / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : T ≤ 4 * (T / 4) + 3)
    have h12 : (r:ℝ) / ((T / 4 : ℕ) : ℝ) ≤ 8 / c := by
      rw [div_le_div_iff₀ hl' hc0]
      linarith
    refine h10.trans (mul_le_mul_of_nonneg_right ?_ hb.le)
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) h12 hρ) (by positivity)
      (abs_nonneg _)
  have h13 : double i j ν (T / 4) ^ 2 ≤ D ^ 2 * b ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (p.double_pos _).le hd 2
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine hsq.trans ?_
  have h14 := (abs_le.mp hw).2
  have h15 := (abs_le.mp h8).2
  have h17 := (abs_le.mp h9).2
  refine (mul_le_mul_of_nonneg_left (show _ ≤ η * X ^ 2 by linarith) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right h13 (by positivity)).trans ?_
  have h18 : D ^ 2 * η ≤ ε ^ 2 := by
    unfold η
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε]
  calc D ^ 2 * b ^ 2 * (η * X ^ 2) = D ^ 2 * η * (b * X) ^ 2 := by ring
    _ ≤ ε ^ 2 * (b * X) ^ 2 := by gcongr
    _ = _ := by simp only [X]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
