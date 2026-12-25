module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.ConvexJet

/-! The fourth charge of a site in the field against its tangent at zero field, the
fourth comparison of plateau/score.md (4). The four consecutive ratios are
nonnegative, decreasing and convex, and so is their product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory Set
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}
  {f g d : I → ℝ} {S : Finset I} {t : ℝ}

/-- A nonnegative, decreasing and convex function on the half-line. -/
structure IsProfile (A : ℝ → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ s → 0 ≤ A s
  antitone : AntitoneOn A (Ici 0)
  convex : ConvexOn ℝ (Ici 0) A

theorem IsProfile.mul {A B : ℝ → ℝ} (hA : IsProfile A) (hB : IsProfile B) :
    IsProfile (fun s => A s * B s) where
  nonneg s hs := mul_nonneg (hA.nonneg s hs) (hB.nonneg s hs)
  antitone _ hx _ hy h := mul_le_mul (hA.antitone hx hy h) (hB.antitone hx hy h)
    (hB.nonneg _ hy) (hA.nonneg _ hx)
  convex := hA.convex.mul hB.convex (fun s hs => hA.nonneg s hs) (fun s hs => hB.nonneg s hs)
    (hA.antitone.monovaryOn hB.antitone)

variable (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)

include hij hJ

/-- Positivity of the lower charges at one site. -/
theorem site_pos [Nonempty I] (hg : 0 ≤ g) (hd : 0 ≤ d)
    (h4 : 0 < load u v J i j 0 g (List.replicate 4 d) []) :
    ∀ k ≤ 4, 0 < load u v J i j 0 g (List.replicate k d) [] := by
  have hrep (k : ℕ) : ∀ f ∈ List.replicate k d, 0 ≤ f := fun f hf => by
    rw [List.eq_of_mem_replicate hf]; exact hd
  have h1 : 0 ≤ load u v J i j 0 g (List.replicate 1 d) [] :=
    load_nonneg hij hJ le_rfl hg (hrep 1) (by simp)
  have hstep (k : ℕ) (hk : 0 < load u v J i j 0 g (List.replicate (k + 1) d) []) :
      0 < load u v J i j 0 g (List.replicate k d) [] := by
    have h := chain_le (F := fun k s => load u v J i j (s • d) g (List.replicate k d) [])
      (fun k s => deriv_load u v J i j d g _ [] s)
      (fun k s hs => load_nonneg hij hJ (smul_nonneg hs hd) hg (hrep k) (by simp))
      (fun k s hs => load_rayleigh hij hJ _ _ hd hd (hrep k) (by simp)) k
    simp only [zero_smul] at h
    rw [show load u v J i j 0 g (List.replicate 0 d) [] = 1 from load_one hij g, mul_one] at h
    by_contra hn
    have h2 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) h1
    linarith
  intro k hk
  have h3 := hstep 3 h4
  have h2 := hstep 2 h3
  have h1' := hstep 1 h2
  interval_cases k
  exacts [hstep 0 h1', h1', h2, h3, h4]

/-- The insertion of four labels lies above its tangent. -/
theorem fourth_tangent [Nonempty I] (hg : 0 ≤ g) (hd : 0 ≤ d)
    (h4 : 0 < load u v J i j 0 g (List.replicate 4 d) []) {s : ℝ} (hs : 0 < s) :
    load u v J i j 0 g (List.replicate 4 d) [] -
      s * (load u v J i j 0 g [g] [] * load u v J i j 0 g (List.replicate 4 d) [] -
        load u v J i j 0 g (g :: List.replicate 4 d) []) ≤
      load u v J i j (s • g) g (List.replicate 4 d) [] / load u v J i j (s • g) g [] [] := by
  have hrep (k : ℕ) : ∀ f ∈ List.replicate k d, 0 ≤ f := fun f hf => by
    rw [List.eq_of_mem_replicate hf]; exact hd
  have hC := site_pos (u := u) (v := v) hij hJ hg hd h4
  have hpos (k : ℕ) (hk : k ≤ 4) (r : ℝ) (hr : 0 ≤ r) :
      0 < load u v J i j (r • g) g (List.replicate k d) [] := by
    have h0 := hC k hk
    refine h0.trans_le (le_of_eq_of_le (by rw [zero_smul]) (compare_deriv
      (deriv_load u v J i j g g (List.replicate k d) [])
      (fun s => hasDerivAt_const s (load u v J i j ((0 : ℝ) • g) g (List.replicate k d) [])) le_rfl
      (fun s hs => load_nonneg hij hJ (smul_nonneg hs hg) hg
        (List.forall_mem_cons.mpr ⟨hg, hrep k⟩) (by simp)) hr))
  have hq (k : ℕ) (hk : k ≤ 3) : IsProfile (quotient u v J i j g g d (List.replicate k d)) :=
    ⟨fun r hr => div_nonneg (hpos (k + 1) (by omega) r hr).le (hpos k (by omega) r hr).le,
      quotient_antitone hij hJ hg hg hd (hrep k) (hpos k (by omega)),
      quotient_convex hij hJ hg hg hd (hrep k) (hpos k (by omega))⟩
  let A (r : ℝ) : ℝ := load u v J i j (r • g) g (List.replicate 4 d) [] /
    load u v J i j (r • g) g [] []
  have hA : ConvexOn ℝ (Ici 0) A := by
    refine ((((hq 0 (by norm_num)).mul (hq 1 (by norm_num))).mul (hq 2 (by norm_num))).mul
      (hq 3 le_rfl)).convex.congr fun r hr => ?_
    have p0 := (hpos 0 (by norm_num) r hr).ne'
    have p1 := (hpos 1 (by norm_num) r hr).ne'
    have p2 := (hpos 2 (by norm_num) r hr).ne'
    have p3 := (hpos 3 (by norm_num) r hr).ne'
    change load u v J i j (r • g) g (List.replicate 1 d) [] /
        load u v J i j (r • g) g (List.replicate 0 d) [] *
      (load u v J i j (r • g) g (List.replicate 2 d) [] /
        load u v J i j (r • g) g (List.replicate 1 d) []) *
      (load u v J i j (r • g) g (List.replicate 3 d) [] /
        load u v J i j (r • g) g (List.replicate 2 d) []) *
      (load u v J i j (r • g) g (List.replicate 4 d) [] /
        load u v J i j (r • g) g (List.replicate 3 d) []) =
      load u v J i j (r • g) g (List.replicate 4 d) [] /
        load u v J i j (r • g) g (List.replicate 0 d) []
    field_simp
  have hdA : HasDerivAt A (load u v J i j 0 g (g :: List.replicate 4 d) [] -
      load u v J i j 0 g (List.replicate 4 d) [] * load u v J i j 0 g [g] []) 0 := by
    refine ((deriv_load u v J i j g g (List.replicate 4 d) [] 0).div
      (deriv_load u v J i j g g [] [] 0) (hpos 0 (by norm_num) 0 le_rfl).ne').congr_deriv ?_
    rw [zero_smul, load_one hij]
    ring
  have h := tangent_convex hA hdA hs
  have h0 : A 0 = load u v J i j 0 g (List.replicate 4 d) [] := by
    simp only [A]
    rw [zero_smul, load_one hij, div_one]
  rw [h0] at h
  refine le_trans (le_of_eq ?_) h
  ring

/-- The fourth comparison. -/
theorem fourth (hf : ∀ x, 0 ≤ f x) (ht : 0 < t) (x : I) :
    (t ^ 2 / 2) ^ 2 * (touch (gibbs (exchange u v J)) i j S f {x} -
      50 * t ^ 2 * leak (gibbs (exchange u v J)) i j S f {x}) ≤
    corr (gibbs (exchange u v J)) (fun σ => coord i j (σ x) ^ 4 *
      (Real.exp (t * √2 * part i S f σ) : ℂ)) / tiltMass (gibbs (exchange u v J)) i S f t := by
  have : Nonempty I := ⟨x⟩
  have hg := cut_nonneg (S := S) hf
  have hd := dot_nonneg x
  have hrep : ∀ f ∈ List.replicate 4 (dot x), 0 ≤ f := fun f hf => by
    rw [List.eq_of_mem_replicate hf]; exact hd
  have hw := reach_nonneg (u := u) (v := v) (S := S) hij hJ hf x
  have hb := loss_nonneg (u := u) (v := v) (S := S) hij hJ hf x
  have hC := site_table (u := u) (v := v) (J := J) hij S f 4 x
  have hT : touch (gibbs (exchange u v J)) i j S f {x} =
      load u v J i j 0 (cut S f) (List.replicate 4 (dot x)) [] := by
    rw [hC, touch, Finset.sum_singleton]
    norm_num [Nat.factorial]
  have hy4 : (t / √2) ^ 4 = (t ^ 2 / 2) ^ 2 := by
    rw [show (t / √2) ^ 4 = ((t / √2) ^ 2) ^ 2 by ring, div_pow, Real.sq_sqrt (by norm_num)]
  have hs : 0 < t ^ 2 / 2 := by positivity
  rw [insertion_eq hij S f 4 ht x, hT, leak, Finset.sum_singleton, hy4]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hn : 0 ≤ reach (gibbs (exchange u v J)) i j S f x ^ 3 *
      loss (gibbs (exchange u v J)) i j S f x := mul_nonneg (pow_nonneg hw 3) hb
  rcases (load_nonneg (u := u) (v := v) hij hJ le_rfl hg hrep (M := []) (by simp)).eq_or_lt with h0 | h0
  · rw [← h0]
    refine le_trans ?_ (div_nonneg (load_nonneg hij hJ (smul_nonneg hs.le hg) hg hrep (by simp))
      (load_pos hij hJ hg hg hs.le).le)
    have := mul_nonneg (sq_nonneg t) hn
    linarith
  · have h1 := fourth_tangent (u := u) (v := v) hij hJ hg hd h0 hs
    have h2 := jet_bound (u := u) (v := v) hij hJ hg hd (site_pos hij hJ hg hd h0)
    rw [← loss_eq hij, ← reach_eq hij] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hs.le
    have h4 := mul_nonneg (sq_nonneg t) hn
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
