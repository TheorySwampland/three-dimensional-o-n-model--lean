module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Moment

/-! # Perturbation of all windows by a fraction of a lattice spacing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Real
variable {ν : Law} {R N : ℝ} {n m : ℕ}

private theorem product_sub {a b : Fin n → ℝ} (hR : 0 < R)
    (ha : ∀ i, |a i| ≤ exp N) (hb : ∀ i, |b i| ≤ exp N)
    (hd : ∀ i, |a i-b i| ≤ exp N / R) :
    |(∏ i, a i) - ∏ i, b i| ≤ (n:ℝ) * exp N ^ n / R := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (a := a ∘ Fin.succ) (b := b ∘ Fin.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hd i.succ)
    have hu : |∏ i : Fin n, a i.succ| ≤ exp N ^ n := by
      rw [Finset.abs_prod, ← Fin.prod_const n]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => ha _)
    simp only [Function.comp_apply] at hi
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    refine (abs_sub_le _ (b 0 * ∏ i : Fin n, a i.succ) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hd 0) hu (abs_nonneg _) (by positivity))
      (mul_le_mul (hb 0) hi (abs_nonneg _) (exp_pos _).le)).trans_eq ?_
    rw [Nat.cast_succ, pow_succ]
    ring

private theorem perturb_budget (hN : 100 ≤ N) (hR : exp (2*N^5) ≤ R)
    (hn : (n:ℝ) ≤ 2*N) (hw : exp N ^ n ≤ budget N) :
    (n:ℝ) * exp N ^ n / R ≤ budget N * exp (-(N^5)) := by
  have hr := (exp_pos _).trans_le hR
  have hb := budget_pos N
  have hx : (n:ℝ) ≤ exp (N^5) := by
    have h₀ : 1 ≤ N := by linarith
    have h₂ := pow_le_pow_right₀ h₀ (show 2 ≤ 5 by decide)
    exact le_trans (by nlinarith : (n:ℝ) ≤ N^5+1) (add_one_le_exp _)
  calc
    _ ≤ exp (N^5) * budget N / exp (2*N^5) := by gcongr
    _ = _ := by
      rw [mul_comm, mul_div_assoc, ← exp_sub]
      ring_nf

private theorem absorb (hN : 100 ≤ N) :
    budget N ^ 2 * exp (-(N^5)) + exp (-(N^5)) ≤ exp (-(N^4)) := by
  have h₁ : 1 ≤ budget N := Real.one_le_exp (by positivity)
  have h₂ : 1 ≤ N := by linarith
  have ht := one_le_pow₀ h₁ (n := 2)
  calc
    _ ≤ 2 * (budget N ^ 2 * exp (-(N^5))) := by
      linarith only [le_mul_of_one_le_left (exp_pos (-(N^5))).le ht]
    _ ≤ exp 1 * (budget N ^ 2 * exp (-(N^5))) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (by positivity)
    _ ≤ _ := by
      rw [budget, sq (exp _), ← exp_add, ← exp_add, ← exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hN (show 0 ≤ N^4 by positivity),
        pow_le_pow_right₀ h₂ (show 2 ≤ 4 by decide), one_le_pow₀ h₂ (n := 2)]

theorem Control.perturb (h : Control ν R N) (hR : exp (2*N^5) ≤ R)
    (hn : (n:ℝ) ≤ 2*N) {f k : Fin n → Weight}
    (hf : ∀ i, WindowBound N (f i)) (hk : ∀ i, WindowBound N (k i))
    (hd : ∀ i x, |f i x - k i x| ≤ exp N / R) (l : Fin n → Fin 2) :
    |(∫ σ, ∏ i, read ν R (f i) (l i) σ ∂ν.toMeasure) -
      (∫ σ, ∏ i, read ν R (k i) (l i) σ ∂ν.toMeasure)| ≤ budget N ^ 2 * exp (-(N^5)) := by
  have h₁ := read_product ν R hf l 1
  have h₂ := read_product ν R hk l 1
  simp only [rotate_one] at h₁ h₂
  rw [h₁,h₂]
  obtain ⟨_, _, hp, hu, hC, hl, hb⟩ := h.pair
  let ρ := (volume : Measure (Config 2 n)).restrict (region n (exp N))
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr (region_finite n _)
  let F := fun x => pointMoment ν R l (turn 1 ∘ x)
  have hs : Square ρ N F := hb.uniform h.free h.pos.le hC hp hu hl hn l 1
  let d := fun x => product f x - product k x
  let c := budget N * exp (-(N^5))
  have hc (x) : |d x| ≤ c := by
    exact (product_sub (a := fun i => f i (x i)) (b := fun i => k i (x i))
      h.pos (fun i => (hf i).bound _) (fun i => (hk i).bound _) (fun i => hd i _)).trans
      (perturb_budget h.large hR hn (hl.weight_le hn))
  have hw := hl.weight_le hn
  have hi := hs.weighted (product_measurable hf) fun x => (product_le hf x).trans hw
  have hj := hs.weighted (product_measurable hk) fun x => (product_le hk x).trans hw
  have hsq (x) : d x ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc x) 2
  have hm : Measurable d := (product_measurable hf).sub (product_measurable hk)
  have hd' : Integrable (fun x => d x ^ 2) ρ := by
    refine (integrable_const (c^2)).mono' (hm.pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq x
  have hb' : (∫ x, d x ^ 2 ∂ρ) ≤ budget N * c ^ 2 := by
    refine (integral_mono hd' (integrable_const _) hsq).trans ?_
    rw [integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((measureReal_restrict_apply_univ _).le.trans
      (hl.region_le hn)) (sq_nonneg _)
  unfold smeared
  rw [← integral_sub hi hj]
  simp only [← sub_mul]
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt hd' hs.finite).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt hb') (Real.sqrt_le_sqrt hs.bound)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  have hpos := budget_pos N
  rw [← Real.sqrt_mul (by positivity)]
  refine Eq.trans (congrArg Real.sqrt ?_) (Real.sqrt_sq (by positivity))
  unfold c
  ring

theorem Control.perturbed_moments (h : Control ν R N) (hR : exp (2*N^5) ≤ R)
    (hq : PlaneBound ν R N m) (hm : (m:ℝ) ≤ 2*N)
    {I : Type*} {f k : I → Weight} (hf : ∀ i, WindowBound N (f i))
    (hk : ∀ i, WindowBound N (k i)) (g : SpinGroup 3)
    (hg : ∀ i, WindowBound N (rotate g (f i)))
    (hd : ∀ i x, |k i x - rotate g (f i) x| ≤ exp N / R) (l : I → Fin 2) :
    Chain.Report.Moments ν (fun i => read ν R (k i) (l i))
      (fun i => read ν R (f i) (l i)) m (exp (-(N^4))) := by
  have ht : Chain.Report.Moments ν (fun i => read ν R (k i) (l i))
      (fun i => read ν R (rotate g (f i)) (l i)) m (budget N ^ 2 * exp (-(N^5))) :=
    fun _ hn v => h.perturb hR ((Nat.cast_le.mpr hn.le).trans hm)
      (f := k ∘ v) (k := fun i => rotate g (f (v i))) (fun i => hk (v i))
      (fun i => hg (v i)) (fun i => hd (v i)) (l ∘ v)
  exact (ht.trans (h.moments hq hm hf l g)).mono le_rfl (absorb h.large)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
