module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! Exponentials of nonnegative combinations of functions whose monomials lie in
a closed cone. The cone used below consists of three readings of one
expansion whose two by two Gram matrix is nonnegative, as in the common
expansion of two copies in continuity/density-energy.md, lines 122–140. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory
open scoped ComplexConjugate

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]

/-- The exponential of a combination with nonnegative coefficients stays in a
closed cone which contains all nonnegative multiples of the monomials. -/
theorem exp_mem {S : Set C(Y,ℂ)} (K : AddSubmonoid C(Y,ℂ)) (hK : IsClosed (K : Set C(Y,ℂ)))
    (hm : ∀ F ∈ Submonoid.closure S, ∀ r : ℝ, 0 ≤ r → (r : ℂ) • F ∈ K)
    {T : Type*} (s : Finset T) (c : T → ℝ) (hc : ∀ t, 0 ≤ c t) (g : T → C(Y,ℂ))
    (hg : ∀ t, g t ∈ S) :
    (⟨fun y => Complex.exp (∑ t ∈ s, (c t : ℂ) * g t y), by fun_prop⟩ : C(Y,ℂ)) ∈ K := by
  classical
  let F : C(Y,ℂ) := ∑ t ∈ s, (c t : ℂ) • g t
  let R : Set C(Y,ℂ) := {G | ∃ (r : ℝ) (H : C(Y,ℂ)), 0 ≤ r ∧ H ∈ Submonoid.closure S ∧
    G = (r : ℂ) • H}
  have hR : ∀ G ∈ AddSubmonoid.closure R, G ∈ K := fun G hG => by
    refine AddSubmonoid.closure_le.mpr ?_ hG
    rintro _ ⟨r,H,hr,hH,rfl⟩
    exact hm H hH r hr
  have hR1 : (1 : C(Y,ℂ)) ∈ R := ⟨1,1,zero_le_one,one_mem _,by simp⟩
  have hRm {G H : C(Y,ℂ)} (hG : G ∈ AddSubmonoid.closure R) (hH : H ∈ AddSubmonoid.closure R) :
      G * H ∈ AddSubmonoid.closure R := by
    induction hG using AddSubmonoid.closure_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add G G' _ _ h h' => rw [add_mul]; exact add_mem h h'
    | mem G hG =>
      induction hH using AddSubmonoid.closure_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add H H' _ _ h h' => rw [mul_add]; exact add_mem h h'
      | mem H hH =>
        obtain ⟨r,G',hr,hG',rfl⟩ := hG
        obtain ⟨t,H',ht,hH',rfl⟩ := hH
        refine AddSubmonoid.subset_closure ⟨r*t,G'*H',mul_nonneg hr ht,mul_mem hG' hH',?_⟩
        rw [smul_mul_smul_comm, Complex.ofReal_mul]
  have hF : F ∈ AddSubmonoid.closure R := sum_mem fun t _ =>
    AddSubmonoid.subset_closure ⟨c t,g t,hc t,Submonoid.subset_closure (hg t),rfl⟩
  have hpow (n : ℕ) : F^n ∈ AddSubmonoid.closure R := by
    induction n with
    | zero => rw [pow_zero]; exact AddSubmonoid.subset_closure hR1
    | succ n ih => rw [pow_succ]; exact hRm ih hF
  have hscale (n : ℕ) : ((n.factorial : ℂ)⁻¹) • F^n ∈ AddSubmonoid.closure R := by
    have h : (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • (1 : C(Y,ℂ)) ∈ AddSubmonoid.closure R :=
      AddSubmonoid.subset_closure ⟨(n.factorial : ℝ)⁻¹,1,by positivity,one_mem _,rfl⟩
    have h' := hRm h (hpow n)
    rw [smul_mul_assoc, one_mul] at h'
    simpa using h'
  have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) F
  have he : NormedSpace.exp F = ⟨fun y => Complex.exp (∑ t ∈ s, (c t : ℂ) * g t y), by fun_prop⟩ := by
    ext y
    have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ y) (continuous_eval_const y) F
    refine h.trans ((congrFun Complex.exp_eq_exp_ℂ _).symm.trans ?_)
    change Complex.exp (F y) = _
    simp [F, ContinuousMap.sum_apply]
  rw [← he]
  refine hK.mem_of_tendsto hs (Filter.Eventually.of_forall fun S => ?_)
  refine hR _ (sum_mem fun n _ => ?_)
  rw [NormedSpace.expSeries_apply_eq]
  exact hscale n

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The integral of one of three readings. -/
def reading (G : C(Fin 3 × X,ℂ)) (k : Fin 3) : ℂ := ∫ x, G (k,x) ∂μ

theorem reading_integrable (G : C(Fin 3 × X,ℂ)) (k : Fin 3) :
    Integrable (fun x => G (k,x)) μ :=
  (G.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem reading_add (G H : C(Fin 3 × X,ℂ)) (k : Fin 3) :
    reading μ (G+H) k = reading μ G k + reading μ H k :=
  integral_add (reading_integrable μ G k) (reading_integrable μ H k)

theorem continuous_reading (k : Fin 3) : Continuous (fun G : C(Fin 3 × X,ℂ) => reading μ G k) := by
  refine (LipschitzWith.of_dist_le_mul (K := (μ.real Set.univ).toNNReal) fun G H => ?_).continuous
  rw [dist_eq_norm, reading, reading, ← integral_sub (reading_integrable μ G k)
    (reading_integrable μ H k), Real.coe_toNNReal _ measureReal_nonneg, mul_comm]
  exact norm_integral_le_of_norm_le_const (C := dist G H) (ae_of_all _ fun x => by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _)

/-- The three readings are real and form a nonnegative quadratic form. -/
def gramCone : AddSubmonoid C(Fin 3 × X,ℂ) where
  carrier := {G | (∀ k, (reading μ G k).im = 0) ∧ ∀ s t : ℝ,
    0 ≤ s^2 * (reading μ G 0).re + 2*s*t * (reading μ G 1).re + t^2 * (reading μ G 2).re}
  zero_mem' := by simp [reading]
  add_mem' := by
    rintro G H ⟨h1,h2⟩ ⟨k1,k2⟩
    refine ⟨fun k => by rw [reading_add, Complex.add_im, h1, k1, add_zero], fun s t => ?_⟩
    simp only [reading_add, Complex.add_re]
    linarith only [h2 s t, k2 s t]

theorem isClosed_gramCone : IsClosed (gramCone μ : Set C(Fin 3 × X,ℂ)) := by
  have hr (k : Fin 3) := continuous_reading (X := X) μ k
  have h1 : IsClosed {G : C(Fin 3 × X,ℂ) | ∀ k, (reading μ G k).im = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq (Complex.continuous_im.comp (hr k)) continuous_const
  have h2 : IsClosed {G : C(Fin 3 × X,ℂ) | ∀ s t : ℝ,
      0 ≤ s^2 * (reading μ G 0).re + 2*s*t * (reading μ G 1).re + t^2 * (reading μ G 2).re} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_le continuous_const ?_
    exact ((continuous_const.mul (Complex.continuous_re.comp (hr 0))).add
      (continuous_const.mul (Complex.continuous_re.comp (hr 1)))).add
        (continuous_const.mul (Complex.continuous_re.comp (hr 2)))
  exact h1.inter h2

variable {μ} in
theorem gramCone_sq_le {G : C(Fin 3 × X,ℂ)} (hG : G ∈ gramCone μ) :
    0 ≤ (reading μ G 0).re ∧ 0 ≤ (reading μ G 2).re ∧
      (reading μ G 1).re^2 ≤ (reading μ G 0).re * (reading μ G 2).re := by
  have h := hG.2
  have h0 := h 1 0
  have h2 := h 0 1
  simp only [one_pow, one_mul, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, zero_add] at h0 h2
  refine ⟨h0,h2,?_⟩
  have hd := discrim_le_zero (a := (reading μ G 0).re) (b := 2 * (reading μ G 1).re)
    (c := (reading μ G 2).re) fun x => by
      have hx := h x 1
      linarith only [hx]
  rw [discrim] at hd
  linarith only [hd]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
