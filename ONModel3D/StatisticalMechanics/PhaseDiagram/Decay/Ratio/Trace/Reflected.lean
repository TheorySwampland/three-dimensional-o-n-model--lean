module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Size

/-! The reflected form on words is bilinear and nonnegative on its diagonal, and the
reflected square of the constant window is bounded, arrival/hilbert.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial Finset MeasureTheory
open Duration (Window window two)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_nonneg)
open scoped ComplexConjugate

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {k : Fin 3} {up : Bool} {m h : ℤ} {F G H : Word}

theorem observe_local {S : Set Site} {c : ℤ} (hF : Graded S c F) {σ τ : SpinConfiguration N}
    (h : Set.EqOn σ τ S) : observe i j σ F = observe i j τ F := by
  have h1 : supported ℝ {l : Site × Bool | l.1 ∈ S} ≤
      AlgHom.equalizer (observe i j σ) (observe i j τ) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨l, hl, rfl⟩
    change observe i j σ (X l) = observe i j τ (X l)
    simp only [observe, aeval_X, letter]
    rw [h hl]
  exact h1 hF.support

theorem continuous_pair (F G : Word) : Continuous fun σ : SpinConfiguration N =>
    observe i j σ F * conj (observe i j (σ ∘ (Normal.axis k).mirror h) G) := by
  refine (continuous_observe i j F).mul (Complex.continuous_conj.comp ?_)
  exact (continuous_observe i j G).comp
    (continuous_pi fun x => continuous_apply ((Normal.axis k).mirror h x))

theorem integrable_pair (F G : Word) : Integrable (fun σ : SpinConfiguration N =>
    (observe i j σ F * conj (observe i j (σ ∘ (Normal.axis k).mirror h) G)).re) ν.toMeasure :=
  (Complex.continuous_re.comp (continuous_pair F G)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- The reflected form as a bilinear map. -/
def reflectedForm (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (h : ℤ) : LinearMap.BilinForm ℝ Word :=
  LinearMap.mk₂ ℝ (reflected i j ν k h)
    (fun F F' G => by
      rw [reflected, reflected, reflected, ← integral_add (integrable_pair F G) (integrable_pair F' G)]
      exact integral_congr_ae (.of_forall fun σ => by
        simp only [map_add, add_mul, Complex.add_re]))
    (fun c F G => by
      rw [reflected, reflected, smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun σ => by
        simp only [map_smul, Complex.real_smul, mul_assoc, Complex.re_ofReal_mul]))
    (fun F G G' => by
      rw [reflected, reflected, reflected, ← integral_add (integrable_pair F G) (integrable_pair F G')]
      exact integral_congr_ae (.of_forall fun σ => by
        simp only [map_add, mul_add, Complex.add_re]))
    (fun c F G => by
      rw [reflected, reflected, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      simp only [map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
      rw [mul_left_comm, Complex.re_ofReal_mul])

theorem reflectedForm_apply (F G : Word) :
    reflectedForm i j ν k h F G = reflected i j ν k h F G := rfl

theorem side_plane {S : Set Site} (hs : S ⊆ side k up m) :
    S ⊆ {x | (Normal.axis k).ht x ≤ height up m} ∨ S ⊆ {x | height up m ≤ (Normal.axis k).ht x} := by
  cases up
  · exact .inl fun x hx => by simpa [side, height, Normal.ht] using hs hx
  · exact .inr fun x hx => by simpa [side, height, Normal.ht] using hs hx

theorem reflected_nonneg (hr : IsReflectionPositiveState ν.toMeasure) {S : Set Site}
    (hS : S.Finite) (hs : S ⊆ side k up m) {c : ℤ} (hF : Graded S c F) :
    0 ≤ reflected i j ν k (height up m) F F :=
  complex_nonneg hr (.axis k) hS (side_plane hs) (continuous_observe i j F)
    fun _ _ h => observe_local hF h

/-- The square of a sum of three words. -/
theorem reflected_three (hr : IsReflectionPositiveState ν.toMeasure) {S : Set Site}
    (hS : S.Finite) (hs : S ⊆ side k up m) {c : ℤ} (hF : Graded S c F) (hG : Graded S c G)
    (hH : Graded S c H) :
    reflected i j ν k (height up m) (F - G - H) (F - G - H) ≤
      3 * (reflected i j ν k (height up m) F F + reflected i j ν k (height up m) G G +
        reflected i j ν k (height up m) H H) := by
  have h1 := reflected_nonneg (i := i) (j := j) hr hS hs (hF.sub (hG.scale (-1)))
  have h2 := reflected_nonneg (i := i) (j := j) hr hS hs (hF.sub (hH.scale (-1)))
  have h3 := reflected_nonneg (i := i) (j := j) hr hS hs (hG.sub hH)
  simp only [C_mul', ← reflectedForm_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
  linarith

theorem reflected_scale (c : ℝ) (F : Word) : reflected i j ν k h (C c * F) (C c * F) =
    c ^ 2 * reflected i j ν k h F F := by
  simp only [C_mul', ← reflectedForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem two_le_total (ht : IsTranslationInvariant ν) {f g : Window} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {B : ℝ} (hB : ∀ x ∈ f.support, ∀ y ∈ g.support, charge i j 1 ν (y - x) ≤ B) :
    two i j ν f g ≤ B * ((f.sum fun _ a => a) * g.sum fun _ a => a) := by
  rw [two_sum ht]
  calc _ ≤ ∑ x ∈ f.support, ∑ y ∈ g.support, f x * g y * B :=
        sum_le_sum fun x hx => sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hB x hx y hy) (mul_nonneg (hf x) (hg y))
    _ = _ := by
        rw [Finsupp.sum, Finsupp.sum, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring

theorem window_map (f : Window) (θ : Site → Site) (σ : SpinConfiguration N) :
    window i j f (σ ∘ θ) = window i j (f.mapDomain θ) σ := by
  rw [window, window, Finsupp.sum_mapDomain_index (by simp)
    fun x a b => by push_cast; ring]
  rfl

theorem reflected_leg (f g : Window) : reflected i j ν k h (leg f) (leg g) =
    two i j ν f (g.mapDomain ((Normal.axis k).mirror h)) := by
  rw [two_eq, second, re_integral (continuous_second i j f _), reflected]
  simp only [observe_leg, window_map]

theorem flat_total (D r : ℕ) :
    ((flat D r).sum fun _ a => a) = (2 * r + 1) ^ 3 * (√(D : ℝ) ^ 5)⁻¹ := by
  rw [Finsupp.sum, sum_subset (flat_support D r) fun x _ hx => Finsupp.notMem_support_iff.mp hx,
    sum_congr rfl fun x hx => by rw [flat_apply, ite_eq_left hx], sum_const, nsmul_eq_mul]
  congr 1
  simp only [box, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  have : ((r:ℤ) + 1 - -(r:ℤ)).toNat = 2 * r + 1 := by omega
  rw [this]
  push_cast
  ring

/-- The constant window has a bounded reflected square. -/
theorem flat_bound (hs : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val) {D r : ℕ} (hr : 1 ≤ r)
    (hD : 8 * r ≤ D) :
    reflected i j ν k (height up (2 * D - 1)) (leg (flat D (2 * r))) (leg (flat D (2 * r))) ≤ 375 := by
  classical
  have hD0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hsD : 0 < √(D:ℝ) := Real.sqrt_pos.mpr hD0
  have hsD2 : √(D:ℝ) ^ 2 = D := Real.sq_sqrt hD0.le
  set θ := (Normal.axis k).mirror (height up (2 * D - 1)) with hθ
  have hg : 0 ≤ (flat D (2 * r)).mapDomain θ := by
    intro y
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    refine sum_nonneg fun x _ => ?_
    · beta_reduce
      rw [Finsupp.single_apply]
      split_ifs
      · exact flat_nonneg _ _ x
      · exact le_rfl
  have ht : ((flat D (2 * r)).mapDomain θ).sum (fun _ a => a) = (flat D (2 * r)).sum fun _ a => a :=
    Finsupp.sum_mapDomain_index (by simp) (by simp)
  rw [reflected_leg]
  refine (two_le_total hs.stationary (B := 375 / D) (flat_nonneg _ _) hg ?_).trans ?_
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    have h1 := mem_box.mp (flat_support _ _ hx) k
    have h2 := mem_box.mp (flat_support _ _ hz) k
    have h3 : (θ z) k = height up (2 * D - 1) - z k := by
      change z k + (height up (2 * D - 1) - 2 * z k) * (Pi.single k 1 : Site) k = _
      rw [Pi.single_eq_same]
      ring
    have h4 : (D:ℝ) ≤ dist (θ z - x) 0 := by
      rw [dist_zero_right]
      refine le_trans ?_ (norm_le_pi_norm _ k)
      rw [Pi.sub_apply, h3, Int.norm_eq_abs, ← Int.cast_abs]
      have : (D:ℤ) ≤ |height up (2 * D - 1) - z k - x k| := by
        push_cast at h1 h2
        rw [le_abs]
        cases up <;> simp only [height] <;> [left; right] <;> simp <;> omega
      exact_mod_cast this
    rw [Growth.charge_one hs.stationary hs.isotropic]
    have hN' : (2:ℝ) / N ≤ 1 := by
      rw [div_le_one (by exact_mod_cast N.pos)]
      exact_mod_cast hN
    obtain ⟨h5, h6⟩ := hs.point (θ z - x)
    calc _ ≤ 1 * (375 / (1 + dist (θ z - x) 0)) := mul_le_mul hN' h6 h5 zero_le_one
      _ ≤ 375 / D := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (by norm_num) hD0 (by linarith)
  · rw [ht, flat_total]
    have h1 : (2 * ((2 * r : ℕ) : ℝ) + 1) ≤ √(D:ℝ) ^ 2 := by
      rw [hsD2]
      exact_mod_cast (show 2 * (2 * r) + 1 ≤ D by omega)
    have h2 : (2 * ((2 * r : ℕ) : ℝ) + 1) ^ 3 * (√(D:ℝ) ^ 5)⁻¹ ≤ √(D:ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      calc _ ≤ (√(D:ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = _ := by ring
    calc _ ≤ 375 / (D:ℝ) * (√(D:ℝ) * √(D:ℝ)) := by gcongr
      _ = 375 := by
          rw [← sq, hsD2]
          field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
