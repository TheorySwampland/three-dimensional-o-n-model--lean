module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Result

/-! The fifth coefficient of the negative directional logarithmic derivative. It is a sum of nonnegative residues times even powers of the reciprocal roots, so its sign needs no bound on the roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

open Polynomial Filter
open scoped Topology
variable {p q : ℝ[X]} {a : ℝ} {m : ℕ}

/-- The coefficients of the quotient of q by p, for the constant coefficient one of p. -/
def quot (p q : ℕ → ℝ) : ℕ → ℝ
  | 0 => q 0
  | 1 => q 1 - p 1 * quot p q 0
  | 2 => q 2 - p 1 * quot p q 1 - p 2 * quot p q 0
  | 3 => q 3 - p 1 * quot p q 2 - p 2 * quot p q 1 - p 3 * quot p q 0
  | 4 => q 4 - p 1 * quot p q 3 - p 2 * quot p q 2 - p 3 * quot p q 1 - p 4 * quot p q 0
  | 5 => q 5 - p 1 * quot p q 4 - p 2 * quot p q 3 - p 3 * quot p q 2 - p 4 * quot p q 1 -
      p 5 * quot p q 0
  | _ => 0

theorem blade_quot (h₀ : p.eval 0 = 1) (ha : p.IsRoot a) :
    quot p.coeff (blade p a).coeff 5 = -a⁻¹^6 := by
  obtain ⟨r,hr,he,hb⟩ := split_blade h₀ ha
  rw [hb,he]
  norm_num [quot,coeff_sub,coeff_C_mul,coeff_zero_eq_eval_zero,hr]
  ring

theorem quot_sum (p : ℕ → ℝ) (S : Finset ℝ) (d : ℝ → ℝ) (u : ℝ → ℕ → ℝ) :
    quot p (fun n => ∑ a ∈ S, d a * u a n) 5 = ∑ a ∈ S, d a * quot p (u a) 5 := by
  have h₀ : quot p (fun n => ∑ a ∈ S, d a * u a n) 0 = ∑ a ∈ S, d a * quot p (u a) 0 := by
    simp only [quot]
  have h₁ : quot p (fun n => ∑ a ∈ S, d a * u a n) 1 = ∑ a ∈ S, d a * quot p (u a) 1 := by
    rw [quot,h₀,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [quot]; ring
  have h₂ : quot p (fun n => ∑ a ∈ S, d a * u a n) 2 = ∑ a ∈ S, d a * quot p (u a) 2 := by
    rw [quot,h₀,h₁]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [quot]; ring
  have h₃ : quot p (fun n => ∑ a ∈ S, d a * u a n) 3 = ∑ a ∈ S, d a * quot p (u a) 3 := by
    rw [quot,h₀,h₁,h₂]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [quot]; ring
  have h₄ : quot p (fun n => ∑ a ∈ S, d a * u a n) 4 = ∑ a ∈ S, d a * quot p (u a) 4 := by
    rw [quot,h₀,h₁,h₂,h₃]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [quot]; ring
  rw [quot,h₀,h₁,h₂,h₃,h₄]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp only [quot]; ring

theorem Resolves.fifth (h : Resolves p q) (h₀ : p.eval 0 = 1) : quot p.coeff q.coeff 5 ≤ 0 := by
  obtain ⟨d,hd,rfl⟩ := h
  have he : (∑ a ∈ p.roots.toFinset, C (d a) * blade p a).coeff =
      fun n => ∑ a ∈ p.roots.toFinset, d a * (blade p a).coeff n := by
    funext n
    simp only [finsetSum_coeff,coeff_C_mul]
  rw [he,quot_sum]
  refine Finset.sum_nonpos fun a ha => ?_
  rw [blade_quot h₀ (isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha))]
  exact mul_nonpos_of_nonneg_of_nonpos (hd a ha) (neg_nonpos.mpr (by positivity))

theorem continuous_quot : Continuous fun x : (ℕ → ℝ) × (ℕ → ℝ) => quot x.1 x.2 5 := by
  simp only [quot]
  fun_prop

theorem quot_pass {ι : Type*} {l : Filter ι} [NeBot l] {f g : ι → ℕ → ℝ} {F G : ℕ → ℝ}
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G)) (h : ∀ᶠ i in l, quot (f i) (g i) 5 ≤ 0) :
    quot F G 5 ≤ 0 :=
  le_of_tendsto (continuous_quot.continuousAt.tendsto.comp (hf.prodMk_nhds hg)) h

open StatisticalMechanics.LeeYang
open MvPolynomial (affineLineRestriction)

section
variable {ι : Type*} [Fintype ι] {P : MvPolynomial ι ℝ} {d : ℕ} {e w x : ι → ℝ}

theorem line_fifth (hd : 0 < d) (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hp : ∀ r t : ℝ, 0 < r → 0 < t → P.HyperbolicAt (r • w + t • e))
    (hx : MvPolynomial.eval x P ≠ 0) :
    quot (C (MvPolynomial.eval x P)⁻¹ * affineLineRestriction x e P).coeff
      (C (MvPolynomial.eval x P)⁻¹ * affineLineRestriction x e (dir w P)).coeff 5 ≤ 0 := by
  have hs := he.2 x
  have hn := line_ne_zero hP he x
  have hl : (affineLineRestriction x e (dir w P)).natDegree <
      (affineLineRestriction x e P).natDegree := by
    rw [hP.natDegree_affineLineRestriction_eq x e he.1]
    exact ((dir_homogeneous w hP).natDegree_affineLineRestriction_le x e).trans_lt (by omega)
  have h := resolve hs hn hl fun a ha =>
    local_positive hn ha (order hP he x w a) (positive_line hP hp x)
  refine (h.scale (inv_ne_zero hx)).fifth ?_
  rw [eval_mul,eval_C,line_zero,inv_mul_cancel₀ hx]
end

variable {I : Type*} [Fintype I] {N : ℕ+} {i : Fin N} {x : Axis I N → ℝ}
    {P : ℕ → MvPolynomial (Axis I N) ℝ} {H : (I → Spin N) → ℝ} {f g : I → ℝ}

theorem beam_fifth [Nonempty I] (hs : Stable i P) (hf : ∀ j, 0 ≤ f j)
    (hg : ∀ j, 0 ≤ g j) (hm : 0 < m) (hx : MvPolynomial.eval x (P m) ≠ 0) :
    quot (along x (beam f i) (MvPolynomial.eval x (P m))⁻¹ (P m))
      (along x (beam f i) (MvPolynomial.eval x (P m))⁻¹ (dir (beam g i) (P m))) 5 ≤ 0 := by
  obtain ⟨hd,he⟩ := hs m hm
  let r := (MvPolynomial.eval x (P m))⁻¹
  have hl : 0 < level I m := Nat.mul_pos Fintype.card_pos (by positivity)
  refine quot_pass (l := 𝓝[>] (0:ℝ))
    ((continuous_along x r (P m)).continuousAt.tendsto.comp (beam_limit f i))
    ((continuous_along x r (dir (beam g i) (P m))).continuousAt.tendsto.comp (beam_limit f i)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  let u := beam (fun j => f j + t) i
  have hu : u ∈ future I i := future_beam i fun j => add_pos_of_nonneg_of_pos (hf j) ht
  refine quot_pass (l := 𝓝[>] (0:ℝ)) (tendsto_const_nhds (x := along x u r (P m)))
    ((continuous_dir_along x u r (P m)).continuousAt.tendsto.comp (beam_limit g i)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hv := future_beam i (fun j => add_pos_of_nonneg_of_pos (hg j) hs)
  exact line_fifth hl hd (he u hu)
    (fun _ _ ha hb => he _ (future_add (future_smul hv ha) (future_smul hu hb))) hx

theorem projected_fifth [Nonempty I] (ha : Admits i H) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) :
    quot (charCoeff (fun n => mean H (fun σ => projection f i σ ^ n)))
      (insertCoeff fun n => mean H (fun σ => projection f i σ ^ n * projection g i σ)) 5 ≤ 0 := by
  obtain ⟨hc,x,P,M,r,_,hs,hr⟩ := ha
  let K (σ) := H σ + r
  let B (j : ℕ) := MvPolynomial.eval x (P j)
  have hL : (partition K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (partition_pos (hc.add_const r)).ne'
  have hB : Tendsto (fun j => (B j:ℂ)) atTop (𝓝 (partition K:ℂ)) := by
    simpa only [integral_complex_ofReal,partition,K,B] using hr.tendsto
  refine quot_pass (l := atTop)
    (f := fun j => along x (beam f i) (B j)⁻¹ (P j))
    (g := fun j => along x (beam f i) (B j)⁻¹ (dir (beam g i) (P j)))
    (tendsto_pi_nhds.mpr fun n => ?_) (tendsto_pi_nhds.mpr fun n => ?_) ?_
  · simp only [charCoeff,momentCoeff,← mean_add_const H _ r]
    exact coeff_limit hB hL (tendsto_line hr f n)
  · simp only [insertCoeff,momentCoeff,← mean_add_const H _ r]
    exact coeff_limit hB hL (tendsto_insert hr f g n)
  filter_upwards [eventually_gt_atTop 0,hB.eventually_ne hL] with j hj hx
  exact beam_fifth hs hf hg hj (Complex.ofReal_ne_zero.mp hx)

/-- The mean loss of the fourth moment along one leg is paid by the mean loss of the second moment. -/
theorem one_leg_five [Nonempty I] (ha : Admits i H) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) :
    let u := fun n : ℕ => mean H (fun σ => projection f i σ ^ n)
    let y := fun n : ℕ => mean H (fun σ => projection f i σ ^ n * projection g i σ)
    u 4/24 * y 1 - y 5/120 ≤ u 2/2 * (u 2/2 * y 1 - y 3/6) := by
  intro u y
  have h : quot (charCoeff u) (insertCoeff y) 5 ≤ 0 := projected_fifth ha hf hg
  have h₂ : charCoeff u 2 = -(u 2/2) := by
    rw [charCoeff_even u 1]; norm_num [momentCoeff,Nat.factorial]
  have h₄ : charCoeff u 4 = u 4/24 := by
    rw [charCoeff_even u 2]; norm_num [momentCoeff,Nat.factorial]
  have h₁ : charCoeff u 1 = 0 := charCoeff_odd u 0
  have h₃ : charCoeff u 3 = 0 := charCoeff_odd u 1
  have h₅ : charCoeff u 5 = 0 := charCoeff_odd u 2
  obtain ⟨y₀,y₁,y₃⟩ := insert_values y
  have y₅ : insertCoeff y 5 = -(y 5/120) := by
    have hI : (-Complex.I)^(5+1) = -1 := by
      rw [Even.neg_pow (by decide : Even (5+1)),show Complex.I^(5+1) = Complex.I^4*Complex.I^2 by ring,
        Complex.I_pow_four,Complex.I_sq,one_mul]
    rw [insertCoeff,hI]
    norm_num [momentCoeff,Nat.factorial]
  simp only [quot,h₁,h₂,h₃,h₄,h₅,y₀,y₁,y₃,y₅,zero_mul,mul_zero,sub_zero] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole
end
