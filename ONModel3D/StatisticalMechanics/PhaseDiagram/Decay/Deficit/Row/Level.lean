module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Term

/-! The bound of the martingale of one layer and the number of the large eigenvalues
for one dyadic rank, slow/far.md (12), (8) and (6), along one path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel eigenvector mulVec_eigenvector eigenvector_dot bessel_eigenvector)

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]


/-- The bounds of one path below the height `d`, for one dyadic rank. -/
structure Path (ζ C₀ m κ μ d c₀ : ℝ) (σ K q : ℕ) (N M F D : ℕ → Matrix R C ℝ)
    (A : ℕ → Matrix R R ℝ) (ε : ℕ → ℝ) (e : C → ℕ) (f : ℕ → Fin q) (S : ℝ) (B E : Matrix R R ℝ)
    (Q : Matrix C C ℝ) : Prop where
  rows : Rows σ K N M F D A ε e Q E S
  outside : ∀ j, j < σ ∨ K ≤ j → N j = 0
  upper : ∀ j ≤ K, ∀ y, y ⬝ᵥ A j *ᵥ y ≤ y ⬝ᵥ B *ᵥ y
  upper_norm : Schatten.norm (7/2) B ≤ c₀
  column_norm : Schatten.norm 4 Q ≤ d * m^(-2*μ) / c₀
  rough_norm : total E ≤ d^2
  gram_norm : total (gram N K) ≤ d^2
  row_norm : total (∑ j ∈ range K, N j * (N j)ᵀ) ≤ d^2
  step_nonneg : 0 ≤ S
  step_le : S ≤ d * m^(-2*μ)
  factors : Factors K D (fun j => j < K) √d
  card : (q:ℝ) ≤ C₀ * m^(1/10000:ℝ)
  fibered : Fibered f
  splits : ∃ c : Fin q → ℝ, (∀ b, Splits K F (fun j => j < K ∧ f j = b ∧ ¬ Stop f j) (c b)) ∧
    ∑ b, c b ^ 2 ≤ m^(-2*ζ) * d

/-- A path with cost `S` for the tested increments. The auxiliary bound `U` in `Rows` can
be arbitrarily large and does not enter the scale constraints. -/
structure JumpPath (ζ C₀ m κ μ d c₀ : ℝ) (σ K q : ℕ) (N M F D : ℕ → Matrix R C ℝ)
    (A : ℕ → Matrix R R ℝ) (ε : ℕ → ℝ) (e : C → ℕ) (f : ℕ → Fin q) (U S : ℝ) (B E : Matrix R R ℝ)
    (Q : Matrix C C ℝ) : Prop where
  rows : Rows σ K N M F D A ε e Q E U
  jump_le : ∀ j < K, Jump (N j) S
  outside : ∀ j, j < σ ∨ K ≤ j → N j = 0
  upper : ∀ j ≤ K, ∀ y, y ⬝ᵥ A j *ᵥ y ≤ y ⬝ᵥ B *ᵥ y
  upper_norm : Schatten.norm (7/2) B ≤ c₀
  column_norm : Schatten.norm 4 Q ≤ d * m^(-2*μ) / c₀
  rough_norm : total E ≤ d^2
  gram_norm : total (gram N K) ≤ d^2
  row_norm : total (∑ j ∈ range K, N j * (N j)ᵀ) ≤ d^2
  step_nonneg : 0 ≤ S
  step_le : S ≤ d * m^(-2*μ)
  factors : Factors K D (fun j => j < K) √d
  card : (q:ℝ) ≤ C₀ * m^(1/10000:ℝ)
  fibered : Fibered f
  splits : ∃ c : Fin q → ℝ, (∀ b, Splits K F (fun j => j < K ∧ f j = b ∧ ¬ Stop f j) (c b)) ∧
    ∑ b, c b ^ 2 ≤ m^(-2*ζ) * d

variable {ζ C₀ m κ μ d c₀ W : ℝ} {σ K q Dp L : ℕ} {N M F D : ℕ → Matrix R C ℝ}
  {A : ℕ → Matrix R R ℝ} {ε : ℕ → ℝ} {e : C → ℕ} {f : ℕ → Fin q} {U S : ℝ} {B E : Matrix R R ℝ}
  {Q : Matrix C C ℝ}

theorem Path.tested (h : Path ζ C₀ m κ μ d c₀ σ K q N M F D A ε e f S B E Q) :
    JumpPath ζ C₀ m κ μ d c₀ σ K q N M F D A ε e f S S B E Q :=
  { h with jump_le := fun j hj => jump_of_total (h.rows.small j hj) }

theorem JumpPath.original (h : JumpPath ζ C₀ m κ μ d c₀ σ K q N M F D A ε e f S S B E Q) :
    Path ζ C₀ m κ μ d c₀ σ K q N M F D A ε e f S B E Q :=
  { h with }

theorem mark_fibered (hf : Fibered f) : Fibered (mark f K D d m κ) := by
  refine hf.prod ?_
  by_cases h : κ < 1/20
  · simp only [ite_eq_left h]; exact fibered_of_monotone segment_mono
  · simp only [ite_eq_right h]; exact fun _ _ _ _ _ _ => rfl

/-- The martingale of each layer is small. -/
theorem layer_bound_of_jump (hS : Scale ζ C₀ m κ μ Dp L W) (hd : 0 < d) (hc : 0 < c₀)
    (h : JumpPath ζ C₀ m κ μ d c₀ σ K q N M F D A ε e f U S B E Q) (s : ℕ) {u : ℕ} (hu : u ≤ K) :
    ∑ p, (∑ j ∈ range u, coef N A e (mark f K D d m κ) (columnLevel ζ d m κ) (rowLevel c₀ m κ)
      K Dp (2^(Dp+1)) s j p * ε j)^2 ≤ 32000 * level ζ C₀ m κ W d := by
  classical
  have h0 := hS.m_pos
  have hlam := hS.columnLevel_pos (κ := κ) hd
  have hβ := hS.rowLevel_pos (κ := κ) hc
  have hW := hS.one_le_width
  have hN : ∀ j, K ≤ j → N j = 0 := fun j hj => h.outside j (.inr hj)
  have hr := hS.columns_le hd hN h.gram_norm
  have hL := hS.width_columns hr
  have hrows := hS.rows_le hc h.rows.symm h.upper h.upper_norm
  have hrL := hS.width_rows hrows
  have hmark := hS.marks_le h.card f hd h.factors
  have hr1 : 1 ≤ m^(κ + 2*(ζ/1000)) :=
    Real.one_le_rpow hS.base (by linarith [hS.rank_nonneg, hS.pos])
  obtain ⟨lo,hi,hfam,hrun⟩ := tangent_family (e := e) (D := Dp) (s := s) hlam h.outside hL hr
  simp only [hrun A _ _ ε u hu]
  set X := tangent N e (columnLevel ζ d m κ) K Dp s (2^(Dp+1))
  have hL1 := hS.width_le
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hov := hS.overlap_le
  have hW2 : 1 ≤ W^2 := one_le_pow₀ hW
  have hW4 : W^4 = W^2 * W^2 := by ring
  have hL2 : (L:ℝ)^2 ≤ W^2 := pow_le_pow_left₀ hL0 (by linarith) 2
  have hlay : Layered A (rowLevel c₀ m κ) X lo hi K L ((2*L+1)^2) (m^(κ + 2*(ζ/1000))) (16*W^4) := {
    symm := h.rows.symm
    pos := hβ
    losses_lt := hrL
    le := hfam.le
    nonneg := by positivity
    op := hfam.op
    columns := by
      obtain ⟨J₀,h1,h2⟩ := tangent_columns (N := N) (e := e) (lam := columnLevel ζ d m κ) (K := K)
        (D := Dp) (s := s) (n := 2^(Dp+1))
      exact ⟨J₀, h1, by rw [h2]; omega⟩
    one_le := hr1
    total_le := hfam.total_le
    one_le' := by nlinarith
    removal_le := by nlinarith
    cut_le := by
      calc 4 * (L:ℝ)^2 * (2*L+1)^2 ≤ 4 * W^2 * (4 * W^2) := by gcongr
        _ = _ := by ring
    op_le := by nlinarith }
  -- the two variations
  obtain ⟨c,hF,hc'⟩ := h.splits
  have tF := splits_le (lab := mark f K D d m κ) hlay hu (G := F) (c := c) fun b => by
    obtain ⟨n,T,i,time,U,V,h1,h2,h3⟩ := hF b
    refine ⟨n,T,i,time,U,V,h1,fun j hj => h2 j ⟨hj.1, hj.2.1, fun h' => hj.2.2 fun h'' => ?_⟩,h3⟩
    exact h' (congrArg Prod.fst h'')
  have tF' := tF.trans (hS.splits_unit hd hc')
  have tD : ∑ p, part A (rowLevel c₀ m κ) (mark f K D d m κ) X lo hi u D p ^ 2 ≤
      4096 * level ζ C₀ m κ W d := by
    by_cases hκ : κ < 1/20
    · have hs : 0 < √d := Real.sqrt_pos.mpr hd
      have h1 : ∀ j < K, gate A (rowLevel c₀ m κ) j = 1 := fun j hj =>
        gate_eq_one (hrows.2 (by intro h'; rw [h'] at hκ; norm_num at hκ)) hj.le
      have h2 := factors_small (lab := mark f K D d m κ) (X := X) (lo := lo) (hi := hi) hu h1
        (φ := √d * m^(-(3/100):ℝ)) (η := segmentCost d m)
        (mul_pos hs (Real.rpow_pos_of_pos h0 _)) h.factors (fun a => by
          have h3 : mark f K D d m κ = fun j => (f j, segment K D (segmentCost d m) j) := by
            ext1 j; rw [mark, ite_eq_left hκ]
          rw [h3]
          exact segment_cheap (mul_nonneg hs.le (Real.rpow_nonneg h0.le _)) f a)
      rw [Fintype.card_fin] at h2
      have h3 := h2.trans (hS.small_unit hd hκ h.card (total_nonneg X) hfam.total_le)
      have h4 : 0 ≤ level ζ C₀ m κ W d := by
        have := hS.one_le
        have := Real.rpow_nonneg h0.le (κ/2 - ζ/10)
        rw [level]; positivity
      linarith
    · have h2 := factors_le (lab := mark f K D d m κ) hlay hu h.factors
      rw [Fintype.card_fin] at h2
      exact h2.trans (hS.factors_unit hd (not_lt.mp hκ) h.card)
  have hlabel := mark_fibered (K := K) (D := D) (d := d) (m := m) (κ := κ) h.fibered
  have htail := tail_le_of_jump (lo := lo) (hi := hi) h.rows.symm h.rows.noise hβ hlabel hu
    le_rfl h.step_nonneg h.jump_le hr1 (by nlinarith) hfam.total_le hfam.op
  have key := path_bound_of_tail h.rows hfam hβ hlabel hu le_rfl htail tF' tD
  refine key.trans ?_
  have hQ := hS.form_le hd hc h.column_norm hfam.op hfam.total_le
  have t1 := hS.ends_le hd hc (sum_nonneg fun l _ => h.rows.pos (X.col l)) hmark hQ
  have t2 := hS.change_unit (κ := κ) hd hrows.1 (fun hκ => by rw [hrows.2 hκ]; simp) h.rough_norm
  have t3 := hS.jump_steps_le hd h.step_nonneg hmark h.step_le
  have t4 : 0 ≤ level ζ C₀ m κ W d := by
    have := hS.one_le
    have := Real.rpow_nonneg h0.le (κ/2 - ζ/10)
    rw [level]; positivity
  linarith

theorem layer_bound (hS : Scale ζ C₀ m κ μ Dp L W) (hd : 0 < d) (hc : 0 < c₀)
    (h : Path ζ C₀ m κ μ d c₀ σ K q N M F D A ε e f S B E Q) (s : ℕ) {u : ℕ} (hu : u ≤ K) :
    ∑ p, (∑ j ∈ range u, coef N A e (mark f K D d m κ) (columnLevel ζ d m κ) (rowLevel c₀ m κ)
      K Dp (2^(Dp+1)) s j p * ε j)^2 ≤ 32000 * level ζ C₀ m κ W d :=
  layer_bound_of_jump hS hd hc h.tested s hu

/-- The number of the large eigenvalues, from the energies of the layers. -/
theorem eigen_count_of_jump (hS : Scale ζ C₀ m κ μ Dp L W) (hd : 0 < d) (hc : 0 < c₀)
    (h : JumpPath ζ C₀ m κ μ d c₀ σ K q N M F D A ε e f U S B E Q) {k : ℕ} (hk : (k:ℝ) = m^κ)
    (hE : ∀ s ≤ Dp, ∑ j ∈ range K, ∑ p, coef N A e (mark f K D d m κ) (columnLevel ζ d m κ)
      (rowLevel c₀ m κ) K Dp (2^(Dp+1)) s j p ^ 2 ≤ m^(ζ/20) * (32000 * level ζ C₀ m κ W d))
    (hG : (gram N K).IsHermitian) :
    #{c | 100000 * C₀ * W^10 * d * m^(-κ/2 - ζ/1000) < hG.eigenvalues c} < k := by
  classical
  have h0 := hS.m_pos
  obtain ⟨z1,z2,z3,z4⟩ := hS.small_exp
  have hp (x : ℝ) : 0 < m^x := Real.rpow_pos_of_pos h0 x
  have hC := hS.one_le
  have hW := hS.one_le_width
  have hlam := hS.columnLevel_pos (κ := κ) hd
  have hβ := hS.rowLevel_pos (κ := κ) hc
  have hN : ∀ j, K ≤ j → N j = 0 := fun j hj => h.outside j (.inr hj)
  have hr := hS.columns_le hd hN h.gram_norm
  have hL := hS.width_columns hr
  have hrows := hS.rows_le hc h.rows.symm h.upper h.upper_norm
  have hS' : ∀ j, (cum N j)ᵀ = cum N j := fun j => gram_transpose _
  have hv : Bessel (lost (cum N) (columnLevel ζ d m κ) K) := lost_bessel hS' hlam
  set lam := columnLevel ζ d m κ
  set x := m^(κ/2 - ζ/1000)
  have hx : 0 < x := hp _
  by_contra! hk'
  obtain ⟨s,hs,hsk⟩ := exists_subset_card_eq hk'
  -- the energy after the choice
  have h1 := after_le (e := e) (K := K) (D := Dp) h.rows.symm hβ hlam h.rows.dead
  have h2 : ∑ s ∈ range (Dp+1), ∑ j ∈ range K, ∑ γ, layer N A e lam (rowLevel c₀ m κ) K Dp s j γ ≤
      (Dp+1) * (32000 * (C₀ * W^8 * (d * x))) := by
    refine (sum_le_card_nsmul _ _ (32000 * (C₀ * W^8 * (d * x))) fun s hs => ?_).trans
      (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
    have h3 := hE s (Nat.le_of_lt_succ (mem_range.mp hs))
    simp only [coef_energy (N := N) (A := A) (e := e) (lab := mark f K D d m κ) (lam := lam)
      (β := rowLevel c₀ m κ) (K := K) (D := Dp) (n := 2^(Dp+1)) (s := s) fun γ t =>
        label_lt (by rw [← dot_self]; exact hv.self_le γ) t] at h3
    refine h3.trans ?_
    rw [level]
    calc _ = 32000 * (C₀ * W^8 * (d * (m^(ζ/20) * m^(κ/2 - ζ/10)))) := by ring
      _ ≤ _ := by
        have h4 : m^(ζ/20) * m^(κ/2 - ζ/10) ≤ x := by
          rw [← Real.rpow_add h0]; exact rpow_exp_le hS.base (by linarith)
        gcongr
  have h3 : √(#(losses A (rowLevel c₀ m κ) K) : ℝ) * √(total (∑ j ∈ range K, N j * (N j)ᵀ)) ≤
      d * x := by
    have h4 : √(total (∑ j ∈ range K, N j * (N j)ᵀ)) ≤ d := by
      rw [Real.sqrt_le_left hd.le]; exact h.row_norm
    by_cases hκ : κ = 1
    · have h5 : √(#(losses A (rowLevel c₀ m κ) K) : ℝ) ≤ x := by
        rw [Real.sqrt_le_left hx.le, rpow_nat h0]
        exact (hrows.1 hκ).trans (rpow_exp_le hS.base (by rw [hκ]; push_cast; linarith))
      rw [mul_comm d]
      exact mul_le_mul h5 h4 (Real.sqrt_nonneg _) hx.le
    · rw [hrows.2 hκ, card_empty, Nat.cast_zero, Real.sqrt_zero, zero_mul]; positivity
  have h4 : (#(losses (cum N) lam K) : ℝ) * (√(total (gram N K)) * √((2^Dp)⁻¹)) ≤ d * x := by
    have h5 : √(total (gram N K)) ≤ d := by
      rw [Real.sqrt_le_left hd.le]; exact h.gram_norm
    have h6 : √((2^Dp)⁻¹) ≤ m^(-5:ℝ) := by
      rw [Real.sqrt_le_left (hp _).le, rpow_nat h0]
      have : m^((-5:ℝ)*(2:ℕ)) = (m^(10:ℝ))⁻¹ := by rw [← Real.rpow_neg h0.le]; norm_num
      rw [this]
      exact inv_anti₀ (hp _) hS.depth
    calc _ ≤ m^(κ + 2*(ζ/1000)) * (d * m^(-5:ℝ)) := by gcongr
      _ = d * (m^(κ + 2*(ζ/1000)) * m^(-5:ℝ)) := by ring
      _ ≤ _ := by
        have : m^(κ + 2*(ζ/1000)) * m^(-5:ℝ) ≤ x := by
          rw [← Real.rpow_add h0]; exact rpow_exp_le hS.base (by linarith)
        gcongr
  have hD := hS.depth_width
  have hD0 : (0:ℝ) ≤ Dp := Nat.cast_nonneg _
  have hdx : 0 < d * x := mul_pos hd hx
  have h5 : after N lam K ≤ 32002 * (C₀ * W^10 * (d * x)) := by
    refine h1.trans ?_
    have a1 : (Dp+1) * (32000 * (C₀ * W^8 * (d * x))) + d * x ≤ W * (32000 * (C₀ * W^8 * (d * x))) := by
      have b1 : 1 * (d*x) ≤ 32000 * (C₀ * W^8 * (d * x)) := by
        have : (1:ℝ) ≤ 32000 * (C₀ * W^8) := by
          have := one_le_pow₀ hW (n := 8)
          nlinarith
        nlinarith
      have b2 : ((Dp:ℝ)+1+1) * (32000 * (C₀ * W^8 * (d * x))) ≤
          W * (32000 * (C₀ * W^8 * (d * x))) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have a2 : 1 * (d*x) ≤ (C₀ * W^10) * (d * x) := by
      have := one_le_pow₀ hW (n := 10)
      refine mul_le_mul_of_nonneg_right (by nlinarith) hdx.le
    have a3 : ((Dp:ℝ)+2) * (∑ s ∈ range (Dp+1), ∑ j ∈ range K, ∑ γ,
        layer N A e lam (rowLevel c₀ m κ) K Dp s j γ + (#(losses (cum N) lam K) : ℝ) *
          (√(total (gram N K)) * √((2^Dp)⁻¹))) ≤ W * (W * (32000 * (C₀ * W^8 * (d * x)))) :=
      mul_le_mul hD ((add_le_add h2 h4).trans a1) (add_nonneg (sum_nonneg fun s _ =>
        sum_nonneg fun j _ => sum_nonneg fun γ _ => by
          rw [layer]; split_ifs
          · exact sum_nonneg fun _ _ => sq_nonneg _
          · exact le_rfl) (by positivity)) (by linarith)
    calc _ ≤ d * x + W * (W * (32000 * (C₀ * W^8 * (d * x)))) := add_le_add h3 a3
      _ = 1 * (d * x) + 32000 * (C₀ * W^10 * (d * x)) := by ring
      _ ≤ _ := by linarith
  -- the eigenvectors
  let w : ↥s → C → ℝ := fun c => eigenvector hG c.val
  have hw : Bessel w := Schatten.bessel_of_orthogonal
    (fun a b hab => by
      rw [eigenvector_dot, ite_eq_right fun h' => hab (Subtype.ext h')])
    fun a => by rw [eigenvector_dot, ite_eq_left rfl]
  have h6 := column_bound hlam hN hw (L := L) (by
    have := Nat.le_mul_of_pos_right (#(losses (cum N) lam K)) (Nat.two_pow_pos (Dp+1))
    omega)
  have h7 (c : ↥s) : w c ⬝ᵥ gram N K *ᵥ w c = hG.eigenvalues c.val := by
    simp only [w]
    rw [mulVec_eigenvector, dotProduct_smul, eigenvector_dot, ite_eq_left rfl, smul_eq_mul, mul_one]
  simp only [h7, Fintype.card_coe, hsk, hk] at h6
  set θ := 100000 * C₀ * W^10 * d * m^(-κ/2 - ζ/1000)
  have h8 : m^κ * θ ≤ ∑ c : ↥s, hG.eigenvalues c.val := by
    have h9 := card_nsmul_le_sum (univ : Finset ↥s) (fun c => hG.eigenvalues c.val) θ
      fun c _ => (mem_filter.mp (hs c.property)).2.le
    rwa [card_univ, Fintype.card_coe, hsk, nsmul_eq_mul, hk] at h9
  have h9 : lam * m^κ = d * x := by
    change d * m^(-κ/2 - ζ/1000) * m^κ = _
    rw [mul_assoc, ← Real.rpow_add h0]; congr 2; ring
  have h10 : m^κ * θ = 100000 * (C₀ * W^10 * (d * x)) := by
    rw [← h9]; change _ = 100000 * (C₀ * W^10 * (d * m^(-κ/2 - ζ/1000) * m^κ)); ring
  have hL2 : (L:ℝ)^2 ≤ W^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [hS.width_le]) 2
  have h11 : (1 + (L:ℝ)^2) * (d * x) ≤ 2 * (C₀ * W^10 * (d * x)) := by
    have a1 : W^2 ≤ W^10 := pow_le_pow_right₀ hW (by norm_num)
    have a2 : (1:ℝ) ≤ W^10 := one_le_pow₀ hW
    have a3 : W^10 ≤ C₀ * W^10 := le_mul_of_one_le_left (by positivity) hC
    have a4 : 1 + (L:ℝ)^2 ≤ 2 * (C₀ * W^10) := by linarith
    nlinarith
  have h12 : 0 < C₀ * W^10 * (d * x) := by positivity
  have h13 : (L:ℝ)^2 * lam * m^κ = (L:ℝ)^2 * (d * x) := by rw [mul_assoc, h9]
  rw [h9, h13] at h6
  linarith

theorem eigen_count (hS : Scale ζ C₀ m κ μ Dp L W) (hd : 0 < d) (hc : 0 < c₀)
    (h : Path ζ C₀ m κ μ d c₀ σ K q N M F D A ε e f S B E Q) {k : ℕ} (hk : (k:ℝ) = m^κ)
    (hE : ∀ s ≤ Dp, ∑ j ∈ range K, ∑ p, coef N A e (mark f K D d m κ) (columnLevel ζ d m κ)
      (rowLevel c₀ m κ) K Dp (2^(Dp+1)) s j p ^ 2 ≤ m^(ζ/20) * (32000 * level ζ C₀ m κ W d))
    (hG : (gram N K).IsHermitian) :
    #{c | 100000 * C₀ * W^10 * d * m^(-κ/2 - ζ/1000) < hG.eigenvalues c} < k :=
  eigen_count_of_jump hS hd hc h.tested hk hE hG

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
