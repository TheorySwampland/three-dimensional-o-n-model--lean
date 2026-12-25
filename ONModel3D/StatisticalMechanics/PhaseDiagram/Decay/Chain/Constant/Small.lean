module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Window

/-! The remainders of the expansion are small: the one at a point of the word with the scale
of the contents, the distant one with the radius, item 5 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {δ d r D : ℝ} {p u : Space} {V : List Piece}

private theorem rate_one {e : ℝ} (he1 : e ≤ 1) :
    rate (5/4) true e = e ^ (-(5/4) : ℝ) ∧ rate (5/4) false e = e ^ (-(1/2) : ℝ) := by
  simp only [rate,ite_true,Bool.false_eq_true,ite_false,min_eq_left he1,and_self]

private theorem power_double {e : ℝ} (he : 0 < e) :
    e ^ 2 * e ^ (-(1/2) : ℝ) * e ^ (-(5/4) : ℝ) = e ^ (1/4 : ℝ) := by
  rw [← Real.rpow_natCast,← Real.rpow_add he,← Real.rpow_add he]
  norm_num

private theorem power_single {e : ℝ} (he : 0 < e) :
    e ^ 2 * e ^ (-(1/2) : ℝ) * e ^ (-(1/2) : ℝ) = e := by
  rw [← Real.rpow_natCast,← Real.rpow_add he,← Real.rpow_add he]
  norm_num

private theorem le_power {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) : e ≤ e ^ (1/4 : ℝ) := by
  conv_lhs => rw [← Real.rpow_one e]
  exact Real.rpow_le_rpow_of_exponent_ge he he1 (by norm_num)

/-- The remainder at a point of the word. -/
theorem near_small (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hV : Clear V) (hδ : 0 < δ) (hd : 3 / 2 * δ < d) (hr0 : 0 < r)
    (hu : ∀ x, ‖x - p‖ ≤ r → d ≤ ‖x - u‖)
    (hs : ∀ b ∈ V, ∀ q ∈ b.region, ∀ x, ‖x - p‖ ≤ r → r ≤ ‖x - q‖) (κ : Kind) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : ℝ) (s : Bool) (L L' : ℕ), 0 < e → e ≤ 1 → 6 * e ≤ r →
      ∀ᶠ R in atTop, |read i j ν (.wave s L' (remnant δ (4 * e) u p) :: (V ++ κ.pieces L e p)) R| ≤
        C * e ^ (1/4 : ℝ) := by
  obtain ⟨K,hK,h1,-⟩ := exists_window_bound
  obtain ⟨K',hK',h2⟩ := exists_well_bound
  have hd0 : 0 < d := by linarith
  let A := 27 * 6 ^ 3 * (K / (d ^ 2 * 4))
  have hA : 0 < A := by positivity
  let B := 27 * (3 / 2) ^ 3 * K'
  have hB : 0 < B := by positivity
  have hw (e : ℝ) (he : 0 < e) (he' : 6 * e ≤ r) (s : Bool) (L' : ℕ) : ∀ᶠ R : ℕ in atTop,
      ((Piece.wave s L' (remnant δ (4 * e) u p)).atom R).weight ≤ A * e ^ 2 := by
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < 6 * e)).eventually_ge_atTop 1] with R hR
    have h3 : ∀ x, ‖x - p‖ ≤ 3 / 2 * (4 * e) → d ≤ ‖x - u‖ := fun x hx => hu x (by linarith)
    refine (weight_ball (c := p) (r := 6 * e) (K := K / (d ^ 2 * (4 * e))) (fun x hx => ?_)
      (fun x => h1 δ (4 * e) d u p x hδ (by positivity) hd h3) (by positivity) hR s).trans_eq ?_
    · rw [mem_closedBall,dist_eq_norm]
      linarith [(near_region hδ (by positivity) hd h3 hx).2]
    · simp only [A]
      field_simp
  have hw' (e : ℝ) (he : 0 < e) (s : Bool) (L : ℕ) : ∀ᶠ R : ℕ in atTop,
      ((Piece.well s L e p).atom R).weight ≤ B * e := by
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < 3 / 2 * e)).eventually_ge_atTop 1] with R hR
    refine (weight_ball (c := p) (r := 3 / 2 * e) (K := K' / e ^ 2) (fun x hx => ?_)
      (fun x => h2 e he _) (by positivity) hR s).trans_eq ?_
    · rw [mem_closedBall,dist_eq_norm]
      exact (well_region he p hx).2
    · simp only [B]
      field_simp
  have hg (e : ℝ) (he : 0 < e) (he' : 6 * e ≤ r) (x : Space)
      (hx : x ∈ tsupport (remnant δ (4 * e) u p)) : 4 * e ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ 6 * e := by
    have h3 := near_region hδ (by positivity) hd (fun x hx => hu x (by linarith)) hx
    exact ⟨h3.1,by linarith [h3.2]⟩
  have hp (e : ℝ) (he : 0 < e) (P : List Piece) (s : Bool) (L' R : ℕ) :
      read i j ν (.wave s L' (remnant δ (4 * e) u p) :: (V ++ P)) R =
        read i j ν ((.wave s L' (remnant δ (4 * e) u p) :: P) ++ V) R :=
    read_perm (List.perm_append_comm.cons _)
  have hq (e : ℝ) (he' : 6 * e ≤ r) (he : 0 < e) (x : Space) (hx : ‖x - p‖ ≤ 6 * e) (b : Piece)
      (hb : b ∈ V) (q : Space) (hq : q ∈ b.region) : e ≤ ‖x - q‖ ∧ r ≤ ‖x - q‖ := by
    have h3 := hs b hb q hq x (hx.trans he')
    exact ⟨by linarith,h3⟩
  have hp0 (e : ℝ) (he : 0 < e) : ‖p - p‖ ≤ 6 * e := by
    rw [sub_self,norm_zero]
    positivity
  have two (b : Bool) (P : Piece) (hP : P.region = {p}) (hPd : P.isDouble = b)
      (hPw : ∀ R, (P.atom R).weight = 1) : ∃ C : ℝ, 0 < C ∧ ∀ (e : ℝ) (s : Bool) (L' : ℕ), 0 < e →
        e ≤ 1 → 6 * e ≤ r → ∀ᶠ R in atTop,
          |read i j ν (.wave s L' (remnant δ (4 * e) u p) :: (V ++ [P])) R| ≤ C * e ^ (1/4 : ℝ) := by
    obtain ⟨C,hC,h3⟩ := size_append h hij hf hr (by norm_num : (1:ℝ) < 5/4) hV hr0 2
    refine ⟨C * A,by positivity,fun e s L' he he1 he' => ?_⟩
    have h4 := h3 ![.wave s L' (remnant δ (4 * e) u p),P] (fun _ => e) ![A * e ^ 2,1] (fun _ => he)
      (by
        have h5 : ∀ x ∈ tsupport (remnant δ (4 * e) u p), e ≤ ‖x - p‖ := fun x hx => by
          linarith [(hg e he he' x hx).1]
        intro k l hkl
        fin_cases k <;> fin_cases l
        · exact absurd rfl hkl
        · intro x hx q hq
          have hq' : q = p := by simpa [hP] using hq
          rw [hq']
          exact h5 x hx
        · intro x hx q hq
          have hx' : x = p := by simpa [hP] using hx
          rw [hx',norm_sub_rev]
          exact h5 q hq
        · exact absurd rfl hkl)
      (by
        intro k b' hb x hx q hq'
        fin_cases k
        · exact hq e he' he x (hg e he he' x hx).2 b' hb q hq'
        · have hx' : x = p := by simpa [hP] using hx
          rw [hx']
          exact hq e he' he p (hp0 e he) b' hb q hq')
      (by
        intro k
        fin_cases k
        · exact hw e he he' s L'
        · exact .of_forall fun R => (hPw R).le)
    filter_upwards [h4] with R h5
    rw [hp e he]
    refine h5.trans ?_
    rw [Fin.prod_univ_two]
    obtain ⟨g1,g2⟩ := rate_one he1
    change C * (A * e ^ 2 * rate (5/4) false e * (1 * rate (5/4) P.isDouble e)) ≤ _
    rw [hPd,one_mul,g2]
    have g3 : e ^ 2 * e ^ (-(1/2) : ℝ) * rate (5/4) b e ≤ e ^ (1/4 : ℝ) := by
      cases b
      · rw [g2,power_single he]
        exact le_power he he1
      · rw [g1,power_double he]
    calc _ = C * A * (e ^ 2 * e ^ (-(1/2) : ℝ) * rate (5/4) b e) := by ring
      _ ≤ _ := by gcongr
  cases κ with
  | double t =>
    obtain ⟨C,hC,h3⟩ := two true (.pole t p) rfl rfl fun R => rfl
    exact ⟨C,hC,fun e s _ L' => h3 e s L'⟩
  | single t =>
    obtain ⟨C,hC,h3⟩ := two false (.spot t p) rfl rfl fun R => by simp [Piece.atom,Atom.weight]
    exact ⟨C,hC,fun e s _ L' => h3 e s L'⟩
  | residue s' t =>
    obtain ⟨C,hC,h3⟩ := size_append h hij hf hr (by norm_num : (1:ℝ) < 5/4) hV hr0 3
    refine ⟨C * A * B,by positivity,fun e s L L' he he1 he' => ?_⟩
    have h6 : ∀ x ∈ tsupport (fun x => well e (x - p)), e ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ 3 / 2 * e :=
      fun x hx => well_region he p hx
    have h7 : ∀ x ∈ tsupport (remnant δ (4 * e) u p), ∀ y ∈ tsupport (fun x => well e (x - p)),
        e ≤ ‖x - y‖ := fun x hx y hy => by
      have g1 := (hg e he he' x hx).1
      have g2 := (h6 y hy).2
      have g3 := norm_sub_le_norm_sub_add_norm_sub x y p
      linarith
    have h5 : ∀ x ∈ tsupport (remnant δ (4 * e) u p), e ≤ ‖x - p‖ := fun x hx => by
      linarith [(hg e he he' x hx).1]
    have h4 := h3 ![.wave s L' (remnant δ (4 * e) u p),.well s' L e p,.pole t p] (fun _ => e)
      ![A * e ^ 2,B * e,1] (fun _ => he)
      (by
        intro k l hkl
        fin_cases k <;> fin_cases l
        · exact absurd rfl hkl
        · exact h7
        · rintro x hx q rfl
          exact h5 x hx
        · intro x hx q hq
          rw [norm_sub_rev]
          exact h7 q hq x hx
        · exact absurd rfl hkl
        · rintro x hx q rfl
          exact (h6 x hx).1
        · rintro x rfl q hq
          rw [norm_sub_rev]
          exact h5 q hq
        · rintro x rfl q hq
          rw [norm_sub_rev]
          exact (h6 q hq).1
        · exact absurd rfl hkl)
      (by
        intro k b' hb x hx q hq'
        fin_cases k
        · exact hq e he' he x (hg e he he' x hx).2 b' hb q hq'
        · exact hq e he' he x ((h6 x hx).2.trans (by linarith)) b' hb q hq'
        · have hx' : x = p := hx
          rw [hx']
          exact hq e he' he p (hp0 e he) b' hb q hq')
      (by
        intro k
        fin_cases k
        · exact hw e he he' s L'
        · exact hw' e he s' L
        · exact .of_forall fun R => le_rfl)
    filter_upwards [h4] with R h8
    rw [hp e he]
    refine h8.trans ?_
    rw [Fin.prod_univ_three]
    obtain ⟨g1,g2⟩ := rate_one he1
    change C * (A * e ^ 2 * rate (5/4) false e * (B * e * rate (5/4) false e) *
      (1 * rate (5/4) true e)) ≤ _
    rw [one_mul,g1,g2]
    have g3 : e * e ^ (-(1/2) : ℝ) ≤ 1 := by
      conv_lhs => rw [← Real.rpow_one_add' he.le (by norm_num)]
      exact Real.rpow_le_one he.le he1 (by norm_num)
    calc _ = C * A * B * ((e ^ 2 * e ^ (-(1/2) : ℝ) * e ^ (-(5/4) : ℝ)) * (e * e ^ (-(1/2) : ℝ))) := by
          ring
      _ ≤ C * A * B * (e ^ (1/4 : ℝ) * 1) := by
          rw [power_double he]
          gcongr
      _ = _ := by ring

/-- The distant remainder. -/
theorem far_small (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hV : Clear V) (hδ : 0 < δ) (hD : ∀ b ∈ V, ∀ q ∈ b.region, ‖q‖ ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (s : Bool) (L : ℕ), 2 ≤ M → 2 * D ≤ M → 2 * (‖u‖ + 2 * δ) ≤ M →
      ∀ᶠ R in atTop, |read i j ν (.wave s L (far δ M u) :: V) R| ≤ C * (M / 2) ^ (-(1/2) : ℝ) := by
  obtain ⟨K,hK,-,h1⟩ := exists_window_bound
  obtain ⟨C,hC,h3⟩ := size_append h hij hf hr (by norm_num : (1:ℝ) < 5/4) hV one_pos 1
  refine ⟨C * (27 * (3 / 2) ^ 3 * K),by positivity,fun M s L hM hM1 hM2 => ?_⟩
  have hM0 : 0 < M := by linarith
  have h4 : ∀ x ∈ tsupport (far δ M u), M ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2 * M := fun x hx => by
    have := far_region hδ (by linarith [norm_nonneg u]) hx
    simpa only [mem_ofPred_eq,sub_zero] using this
  have h5 := h3 ![.wave s L (far δ M u)] (fun _ => M / 2) (fun _ => 27 * (3 / 2) ^ 3 * K)
    (fun _ => by positivity) (fun k l hkl => absurd (Subsingleton.elim k l) hkl)
    (fun k b hb x hx q hq => by
      fin_cases k
      have g1 := (h4 x hx).1
      have g2 := hD b hb q hq
      have g3 := norm_sub_norm_le x q
      constructor <;> linarith)
    (fun k => by
      fin_cases k
      filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop
        (by positivity : 0 < 3 / 2 * M)).eventually_ge_atTop 1] with R hR
      refine (weight_ball (c := 0) (r := 3 / 2 * M) (K := K / M ^ 3) (fun x hx => ?_)
        (fun x => h1 δ M u x hδ hM2) (by positivity) hR s).trans_eq ?_
      · rw [mem_closedBall_zero_iff]
        exact (h4 x hx).2
      · field_simp)
  filter_upwards [h5] with R h6
  refine h6.trans_eq ?_
  rw [Fin.prod_univ_one]
  change C * (27 * (3 / 2) ^ 3 * K * rate (5/4) false (M / 2)) = _
  simp only [rate,Bool.false_eq_true,ite_false]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
