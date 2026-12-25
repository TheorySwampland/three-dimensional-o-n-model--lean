module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Move

/-! The core of the slab principle, item 3 of the survey, for arbitrary outer observables.
When both of them are far along the axis `b`, the plane given on this axis separates them from
the observable in the slab. The two movements bring them back. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_sq_le complex_nonneg)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped ComplexConjugate

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {κ δ L c M η : ℝ} {R w : ℕ}
  {A : Finset Site} {O : SpinConfiguration N → ℂ} {B : Bool → Finset Site}
  {X : Bool → SpinConfiguration N → ℂ} {a b : Fin 3} {s : ℤ}

/-- Both sides are beyond the plane given on the axis `b`. -/
theorem far_move (hr : IsReflectionPositiveState ν.toMeasure) (hS : Scene κ δ L c R w A O B X a b s)
    {Λ : ℝ} (hT : Checked ν (κ / 8) Λ R A O B X M) {p q p' q' : ℕ}
    (hq : (4 * L + 4 * δ) * R ≤ q * w) (hq' : (4 * L + 4 * δ) * R ≤ q' * w)
    (hΛ : 2 * L + κ * (p + 2 * q + p' + 2 * q') ≤ Λ) {k : ℤ} (hk : |(k:ℝ)| ≤ 2 * L * R)
    (hA : ∀ x ∈ A, s * (2 * x b) ≤ s * k) :
    joint ν O X true (go a b s w true p q) (go a b s w false p' q') ^ 2 ≤
      echo ν (.axis b) k O * M := by
  have hR := hS.radius_pos
  have hκ := hS.pos
  have hδ := hS.le
  have hL := (abs_nonneg c).trans hS.center
  have hsz := hS.size
  have hδR : κ * R ≤ δ * R := mul_le_mul_of_nonneg_right hδ (by linarith)
  have hss : (s:ℝ) * s = 1 := by rcases hS.sign with h | h <;> simp [h]
  have hs1 : (s:ℝ) = 1 ∨ (s:ℝ) = -1 := by rcases hS.sign with h | h <;> simp [h]
  set u := go a b s w false p' q'
  set v := go a b s w true p q
  have hk' : |(s:ℝ) * k| ≤ 2 * L * R := by rcases hs1 with h | h <;> simpa [h] using hk
  have hside (t : Bool) (p q : ℕ) (hq : (4 * L + 4 * δ) * R ≤ q * w) (x : Site) (hx : x ∈ B t) :
      (s:ℝ) * k + κ / 8 * R ≤ s * (Normal.axis b).ht (go a b s w t p q + x) := by
    have h1 : |(s:ℝ) * x b| ≤ L * R := by
      have : |(s:ℝ) * x b| = |(x b : ℝ)| := by rcases hS.sign with h | h <;> simp [h]
      exact this.trans_le ((coord_le x b).trans (hS.outside t x hx).1)
    simp only [Normal.axis_ht,Int.cast_mul,Int.cast_ofNat]
    rw [hS.go_b]
    push_cast
    have h7 : (s:ℝ) * (2 * (s * (q * w) + x b)) = 2 * (q * w) + 2 * (s * x b) := by
      linear_combination (2 * (q * w) : ℝ) * hss
    rw [h7]
    have h8 : 0 ≤ L * R := mul_nonneg hL (by linarith)
    linarith [(abs_le.mp h1).1,(abs_le.mp hk').2]
  have h1 : echo ν (.axis b) k (fun σ => moved (X false) u σ * moved (X true) v σ) ≤ M := by
    refine hT.both (.axis b) k u v (-s) (by rcases hs1 with h | h <;> simp [h]) ?_ ?_ ?_ ?_ ?_ ?_
    · refine hk.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      have : 0 ≤ κ * (p + 2 * q + p' + 2 * q') := by positivity
      linarith
    · refine (hS.norm_go _ _ _).trans ?_
      simp only [Int.cast_natCast,Nat.abs_cast]
      have h8 := mul_le_mul_of_nonneg_right hΛ (by linarith : (0:ℝ) ≤ R)
      have h9 : 0 ≤ (2 * L + κ * (p + 2 * q)) * R := by positivity
      nlinarith
    · refine (hS.norm_go _ _ _).trans ?_
      simp only [Int.cast_natCast,Nat.abs_cast]
      have h8 := mul_le_mul_of_nonneg_right hΛ (by linarith : (0:ℝ) ≤ R)
      have h9 : 0 ≤ (2 * L + κ * (p' + 2 * q')) * R := by positivity
      nlinarith
    · exact fun x hx => by linarith [hside false p' q' hq' x hx]
    · exact fun x hx => by linarith [hside true p q hq x hx]
    · exact fun x hx y hy => hS.apart (by omega) (by omega) hx hy
  let G : SpinConfiguration N → ℂ := fun σ => conj (moved (X false) u σ * moved (X true) v σ)
  have hG : Continuous G := Complex.continuous_conj.comp
    ((continuous_moved (hS.smooth' _) u).mul (continuous_moved (hS.smooth' _) v))
  let D : Set Site := (u + ·) '' ↑(B false) ∪ (v + ·) '' ↑(B true)
  have hD : D.Finite := ((B false).finite_toSet.image _).union ((B true).finite_toSet.image _)
  have hGl (σ τ : SpinConfiguration N) (h : Set.EqOn σ τ D) : G σ = G τ := by
    simp only [G,moved_congr (hS.local' false) u (h.mono Set.subset_union_left),
      moved_congr (hS.local' true) v (h.mono Set.subset_union_right)]
  have h2 : joint ν O X true v u = ∫ σ, (O σ * conj (G σ)).re ∂ν.toMeasure := by
    have hc : Continuous fun σ => O σ * conj (G σ) :=
      hS.smooth.mul (Complex.continuous_conj.comp hG)
    refine Eq.trans ?_ (integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
    refine congrArg Complex.re (integral_congr_ae (.of_forall fun σ => ?_))
    simp only [G,Complex.conj_conj,Bool.not_true,mul_assoc]
  have hκR : 0 ≤ κ / 8 * R := by positivity
  have hDs (x : Site) (hx : x ∈ D) : s * k ≤ s * (Normal.axis b).ht x := by
    have h3 : (s:ℝ) * k ≤ s * (Normal.axis b).ht x := by
      rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
      · linarith [hside false p' q' hq' y hy]
      · linarith [hside true p q hq y hy]
    exact_mod_cast h3
  have hechoG : echo ν (.axis b) k G ≤ M := (echo_conj ν _ k _).trans_le h1
  have hechoO : 0 ≤ echo ν (.axis b) k O := complex_nonneg hr _ A.finite_toSet (by
    rcases hS.sign with h | h
    · exact .inl fun x hx => by simpa [h] using hA x hx
    · exact .inr fun x hx => by simpa [h] using hA x hx) hS.smooth hS.local_
  rw [h2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hechoG hechoO)
  rcases hS.sign with h | h
  · refine complex_sq_le hr (.axis b) le_rfl A.finite_toSet (fun x hx => ?_) hD (fun x hx => ?_)
      hS.smooth hS.local_ hG hGl
    · simpa [h] using hA x hx
    · have := hDs x hx
      rw [h] at this
      simpa using this
  · have h5 := complex_sq_le (k := k) (j := k) hr (.axis b) le_rfl hD (fun x hx => by
      have := hDs x hx
      rw [h] at this
      simpa using this) A.finite_toSet (fun x hx => by simpa [h] using hA x hx) hG hGl
      hS.smooth hS.local_
    rw [mul_comm] at h5
    refine le_trans (le_of_eq ?_) h5
    congr 1
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring

theorem joint_zero (t : Bool) (p q : ℕ) (hp : p = 0) (hq : q = 0) :
    moved (X t) (go a b s w t p q) = X t := by
  subst hp hq
  have h : go a b s w t (0:ℕ) (0:ℕ) = 0 := by
    funext l
    simp [go]
  funext σ
  rw [h]
  exact congrArg (X t) (funext fun x => congrArg σ (zero_add x))

/-- The slab principle for arbitrary observables on the two sides of the slab. The constant
`ζ` depends on the observables only through the bounds `M`. -/
theorem slab_core (hr : IsReflectionPositiveState ν.toMeasure) {η : ℝ} (hκ : 0 < κ)
    (hδ : κ ≤ δ) {M : ℕ → ℝ} (hM : ∀ l, 0 ≤ M l) (hη : 0 < η) :
    ∃ (ζ : ℝ) (Λ : ℕ), 0 < ζ ∧
      ∀ (c : ℝ) (R w : ℕ) (A : Finset Site) (O : SpinConfiguration N → ℂ)
        (B : Bool → Finset Site) (X : Bool → SpinConfiguration N → ℂ) (a b : Fin 3) (s k : ℤ),
        Scene κ δ L c R w A O B X a b s →
        (∀ l : ℕ, l ≤ Λ → Checked ν (κ / 8) l R A O B X (M l)) → |(k:ℝ)| ≤ 2 * L * R →
        (∀ x ∈ A, s * (2 * x b) ≤ s * k) → echo ν (.axis b) k O ≤ ζ →
          |(∫ σ, O σ * X false σ * X true σ ∂ν.toMeasure).re| ≤ η := by
  have hδ0 : 0 < δ := hκ.trans_le hδ
  obtain ⟨P,hP⟩ := exists_nat_ge (16 * (4 * L + 4 * δ) / κ)
  let z (n : ℕ) : ℕ := ⌈2 * L + 3 * δ + 1 + κ * ((n:ℝ) + 2)⌉₊
  have hz (n : ℕ) : 2 * L + 3 * δ + 1 + κ * ((n:ℝ) + 2) ≤ (z n : ℝ) := Nat.le_ceil _
  have hzm {n n' : ℕ} (h : n ≤ n') : z n ≤ z n' := by
    refine Nat.ceil_mono ?_
    have : (n:ℝ) ≤ n' := by exact_mod_cast h
    gcongr
  have hle {n : ℕ} {x : ℝ} (h : x ≤ n) : 2 * L + 3 * δ + 1 + κ * (x + 2) ≤ (z n : ℝ) :=
    le_trans (by gcongr) (hz n)
  obtain ⟨ζ₁,K₁,hζ₁,h1⟩ := axis_move (N := N) hr (hM (z 0)) hη P
  obtain ⟨ζ₂,K₂,hζ₂,h2⟩ := axis_move (N := N) hr (hM (z K₁)) hζ₁ P
  obtain ⟨ζ₃,K₃,hζ₃,h3⟩ := diag_move (N := N) hr (hM (z (K₁ + K₂))) hζ₂ P
  obtain ⟨ζ₄,K₄,hζ₄,h4⟩ := diag_move (N := N) hr (hM (z (K₂ + K₁ + 2 * K₃))) hζ₃ P
  set F := K₂ + 2 * K₄ + K₁ + 2 * K₃
  have hMF : 0 < M (z F) + 1 := by linarith [hM (z F)]
  refine ⟨ζ₄ ^ 2 / (M (z F) + 1),z F,by positivity,
    fun c R w A O B X a b s k hS hT hk hA hE => ?_⟩
  have hR := hS.radius_pos
  have hPw {p : ℕ} (hp : P ≤ p) : (4 * L + 4 * δ) * R ≤ p * w := by
    have h5 : 16 * (4 * L + 4 * δ) ≤ p * κ := by
      rw [div_le_iff₀ hκ] at hP
      have : (P:ℝ) ≤ p := by exact_mod_cast hp
      nlinarith
    calc (4 * L + 4 * δ) * R ≤ p * κ / 16 * R := by gcongr; linarith
      _ = p * (κ * R / 16) := by ring
      _ ≤ p * w := mul_le_mul_of_nonneg_left hS.lower (Nat.cast_nonneg _)
  have h5 : |joint ν O X false (go a b s w false (0:ℕ) (0:ℕ)) (go a b s w true (0:ℕ) (0:ℕ))| ≤
      η := by
    refine h1 κ δ L c R w A O B X a b s hS _ (hT _ (hzm (by omega))) false 0
      (hle (by simp)) fun p₁ hp₁ hp₁' => ?_
    rw [joint_swap]
    refine h2 κ δ L c R w A O B X a b s hS _ (hT _ (hzm (by omega))) true p₁
      (hle (by exact_mod_cast hp₁')) fun p₂ hp₂ hp₂' => ?_
    rw [joint_swap]
    refine h3 κ δ L c R w A O B X a b s hS _ (hT _ (hzm (by omega))) false p₁ p₂ 0
      (hPw hp₁) (le_trans (by linarith) (hle (x := p₁ + p₂ + 2 * (0:ℕ)) (by
        push_cast
        have h6 : (p₁:ℝ) ≤ K₁ := by exact_mod_cast hp₁'
        have h7 : (p₂:ℝ) ≤ K₂ := by exact_mod_cast hp₂'
        linarith))) fun q₁ hq₁ hq₁' => ?_
    rw [joint_swap]
    refine h4 κ δ L c R w A O B X a b s hS _ (hT _ (hzm (by omega))) true p₂ p₁ q₁
      (hPw hp₂) (le_trans (by linarith) (hle (x := p₂ + p₁ + 2 * q₁) (by
        push_cast
        have h6 : (p₁:ℝ) ≤ K₁ := by exact_mod_cast hp₁'
        have h7 : (p₂:ℝ) ≤ K₂ := by exact_mod_cast hp₂'
        have h8 : (q₁:ℝ) ≤ K₃ := by exact_mod_cast hq₁'
        linarith))) fun q₂ hq₂ hq₂' => ?_
    have h9 := far_move hr hS (hT _ le_rfl) (p := p₂) (q := q₂) (p' := p₁) (q' := q₁)
      (hPw hq₂) (hPw hq₁) (le_trans (by linarith) (hle (x := p₂ + 2 * q₂ + p₁ + 2 * q₁) (by
        simp only [F]
        push_cast
        have h6 : (p₁:ℝ) ≤ K₁ := by exact_mod_cast hp₁'
        have h7 : (p₂:ℝ) ≤ K₂ := by exact_mod_cast hp₂'
        have h8 : (q₁:ℝ) ≤ K₃ := by exact_mod_cast hq₁'
        have h9 : (q₂:ℝ) ≤ K₄ := by exact_mod_cast hq₂'
        linarith))) hk hA
    refine abs_le_of_sq_le_sq (h9.trans ?_) hζ₄.le
    refine (mul_le_mul_of_nonneg_right hE (hM _)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hMF]
    nlinarith [sq_nonneg ζ₄]
  rw [joint_swap] at h5
  simp only [joint,Bool.not_false,Bool.not_true,joint_zero _ 0 0 rfl rfl] at h5
  exact h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
