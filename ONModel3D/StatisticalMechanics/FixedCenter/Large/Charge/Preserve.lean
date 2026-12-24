module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Cone
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Monomial
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Level

/-! Transfers of a layer preserve the cone of functions with nonnegative
charge coefficients, and pairings in the cone are nonnegative,
continuity/charge-sum.md, lines 37–51. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang
open scoped ComplexConjugate ComplexOrder InnerProductSpace NNReal

variable {N : ℕ+} {B : Type*} [Fintype B] (p : Pairing N)

namespace Pairing

/-- A complex coordinate of one spin in a layer. -/
def generator (e : B × Fin N) : C(B → Spin N, ℂ) :=
  ⟨fun s => p.coordinate e.2 (s e.1).val, (p.continuous_coordinate e.2).comp
    (continuous_subtypeVal.comp (continuous_apply e.1))⟩

/-- The coordinates of two layers. -/
def generatorPair : (B × Fin N) ⊕ (B × Fin N) → C((B → Spin N) × (B → Spin N), ℂ)
  | .inl e => (p.generator e).comp ⟨Prod.fst, continuous_fst⟩
  | .inr e => (p.generator e).comp ⟨Prod.snd, continuous_snd⟩

theorem monomial_form {m : C(B → Spin N, ℂ)}
    (hm : m ∈ Submonoid.closure (Set.range p.generator)) :
    ∃ e : B → Fin N → ℕ, ∀ s, m s = ∏ x, p.monomial (e x) (s x) := by
  classical
  induction hm using Submonoid.closure_induction with
  | mem m hm =>
    obtain ⟨⟨x, c⟩, rfl⟩ := hm
    refine ⟨fun y d => if y = x ∧ d = c then 1 else 0, fun s => ?_⟩
    rw [Finset.prod_eq_single x]
    · change p.coordinate c (s x).val = ∏ d, (p.coordinate d (s x).val)^(if x = x ∧ d = c then 1 else 0)
      rw [Finset.prod_eq_single c]
      · rw [ite_eq_left ⟨rfl, rfl⟩, pow_one]
      · intro d _ hd
        rw [ite_eq_right (fun h => hd h.2), pow_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro y _ hy
      refine Finset.prod_eq_one fun d _ => ?_
      change (p.coordinate d (s y).val)^(if y = x ∧ d = c then 1 else 0) = 1
      rw [ite_eq_right (fun h => hy h.1), pow_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  | one => exact ⟨0, fun s => by simp [monomial]⟩
  | mul m n _ _ hm hn =>
    obtain ⟨e, he⟩ := hm
    obtain ⟨f, hf⟩ := hn
    refine ⟨fun x c => e x c + f x c, fun s => ?_⟩
    rw [ContinuousMap.mul_apply, he, hf, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [monomial, pow_add, Finset.prod_mul_distrib]

theorem integral_generator_nonneg {m : C(B → Spin N, ℂ)}
    (hm : m ∈ Submonoid.closure (Set.range p.generator)) : 0 ≤ ∫ s, m s ∂prior B N := by
  obtain ⟨e, he⟩ := p.monomial_form hm
  simp only [he]
  rw [integral_fintype_prod_eq_prod (E := fun _ : B => Spin N) (fun x s => p.monomial (e x) s)
    (μ := fun _ => sphereLaw N)]
  exact Finset.prod_nonneg fun x _ => p.integral_monomial_nonneg (e x)

/-- Integration of the second layer. -/
def integrate : C((B → Spin N) × (B → Spin N), ℂ) →L[ℂ] C(B → Spin N, ℂ) :=
  (Charge.op (prior B N)).flip 1

theorem integrate_apply (F : C((B → Spin N) × (B → Spin N), ℂ)) (s : B → Spin N) :
    integrate F s = ∫ t, F (s, t) ∂prior B N := by
  change (∫ t, F (s, t) * 1 ∂prior B N) = _
  simp only [mul_one]

omit [Fintype B] in
theorem monomial_split {m : C((B → Spin N) × (B → Spin N), ℂ)}
    (hm : m ∈ Submonoid.closure (Set.range p.generatorPair)) :
    ∃ a ∈ Submonoid.closure (Set.range (p.generator (B := B))),
      ∃ b ∈ Submonoid.closure (Set.range (p.generator (B := B))), ∀ s t, m (s, t) = a s * b t := by
  induction hm using Submonoid.closure_induction with
  | mem m hm =>
    obtain ⟨e | e, rfl⟩ := hm
    · exact ⟨_, Submonoid.subset_closure ⟨e, rfl⟩, 1, one_mem _, fun s t => (mul_one _).symm⟩
    · exact ⟨1, one_mem _, _, Submonoid.subset_closure ⟨e, rfl⟩, fun s t => (one_mul _).symm⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, fun _ _ => (one_mul (1:ℂ)).symm⟩
  | mul m n _ _ hm hn =>
    obtain ⟨a, ha, b, hb, h⟩ := hm
    obtain ⟨c, hc, d, hd, h'⟩ := hn
    refine ⟨a * c, mul_mem ha hc, b * d, mul_mem hb hd, fun s t => ?_⟩
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply, h, h']
    ring

theorem integrate_mem {F : C((B → Spin N) × (B → Spin N), ℂ)} (hF : F ∈ cone p.generatorPair) :
    integrate F ∈ cone (p.generator (B := B)) := by
  refine map_mem_of_monomial integrate (fun m hm => ?_) hF
  obtain ⟨a, ha, b, hb, h⟩ := p.monomial_split hm
  have hb0 := p.integral_generator_nonneg hb
  have he : integrate m = (((∫ t, b t ∂prior B N).re : ℝ) : ℂ) • a := by
    ext s
    rw [integrate_apply]
    simp only [h, integral_const_mul]
    rw [ContinuousMap.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    exact (Complex.eq_re_of_ofReal_le (r := 0) (by simpa only [Complex.ofReal_zero] using hb0))
  rw [he]
  exact smul_mem_cone (Subalgebra.le_topologicalClosure _ (by
    rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, Algebra.adjoin_eq_span]
    exact Submodule.subset_span ha)) (Complex.nonneg_iff.mp hb0).1

/-- A function of one layer read in a pair of layers. -/
def lift (f : C((B → Spin N) × (B → Spin N), B → Spin N)) :
    C(B → Spin N, ℂ) →L[ℂ] C((B → Spin N) × (B → Spin N), ℂ) :=
  LinearMap.mkContinuous ⟨⟨fun g => g.comp f, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun g => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z => g.norm_coe_le_norm (f z)

omit [Fintype B] in
theorem lift_mem (k : Bool) {f : C(B → Spin N, ℂ)} (hf : f ∈ cone p.generator) :
    lift (if k then ⟨Prod.fst, continuous_fst⟩ else ⟨Prod.snd, continuous_snd⟩) f ∈
      cone (p.generatorPair (B := B)) := by
  refine map_mem_of_monomial _ (fun m hm => ?_) hf
  induction hm using Submonoid.closure_induction with
  | mem m hm =>
    obtain ⟨e, rfl⟩ := hm
    cases k
    · exact mem_cone p.generatorPair (Sum.inr e)
    · exact mem_cone p.generatorPair (Sum.inl e)
  | one => exact (cone _).one_mem
  | mul a b _ _ ha hb => exact (cone _).mul_mem ha hb

theorem op_mem {K : C((B → Spin N) × (B → Spin N), ℂ)} (hK : K ∈ cone p.generatorPair)
    {f : C(B → Spin N, ℂ)} (hf : f ∈ cone p.generator) :
    Charge.op (prior B N) K f ∈ cone (p.generator (B := B)) := by
  have h := p.integrate_mem ((cone _).mul_mem hK (p.lift_mem false hf))
  have he : integrate (K * lift (if false then ⟨Prod.fst, continuous_fst⟩ else
      ⟨Prod.snd, continuous_snd⟩) f) = Charge.op (prior B N) K f := by
    ext s
    rw [integrate_apply]
    rfl
  rwa [he] at h

omit [Fintype B] in
theorem star_mem {f : C(B → Spin N, ℂ)} (hf : f ∈ cone p.generator) :
    star f ∈ cone (p.generator (B := B)) := by
  have ha : ∀ g ∈ Algebra.adjoin ℝ≥0 (Set.range (p.generator (B := B))), star g ∈ cone p.generator := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem m hm =>
      obtain ⟨⟨x, c⟩, rfl⟩ := hm
      have he : star (p.generator (B := B) (x, c)) = p.generator (x, p.swap c) := by
        ext s
        exact p.coordinate_conj c _
      rw [he]
      exact mem_cone p.generator _
    | algebraMap r =>
      have he : star (algebraMap ℝ≥0 C(B → Spin N, ℂ) r) = algebraMap ℝ≥0 C(B → Spin N, ℂ) r := by
        ext s
        exact Complex.conj_ofReal _
      rw [he]
      exact (cone _).algebraMap_mem r
    | add a b _ _ ha hb => rw [star_add]; exact (cone _).add_mem ha hb
    | mul a b _ _ ha hb => rw [star_mul']; exact (cone _).mul_mem ha hb
  have hc : IsClosed {g : C(B → Spin N, ℂ) | star g ∈ cone p.generator} :=
    (isClosed_cone p.generator).preimage continuous_star
  exact closure_minimal (fun g hg => ha g hg) hc hf

theorem integral_mem_nonneg {f : C(B → Spin N, ℂ)} (hf : f ∈ cone p.generator) :
    0 ≤ (∫ s, f s ∂prior B N).re := by
  let L := dotRight (prior B N) (1 : C(B → Spin N, ℂ))
  have hL (g : C(B → Spin N, ℂ)) : L g = ∫ s, g s ∂prior B N := by
    change (∫ s, conj (1:ℂ) * g s ∂prior B N) = _
    simp only [map_one, one_mul]
  have ha : ∀ g ∈ Algebra.adjoin ℝ≥0 (Set.range (p.generator (B := B))), 0 ≤ (L g).re := by
    intro g hg
    have hs : g ∈ Submodule.span ℝ≥0
        (Submonoid.closure (Set.range (p.generator (B := B))) : Set C(B → Spin N, ℂ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact hg
    clear hg
    induction hs using Submodule.span_induction with
    | mem m hm => rw [hL]; exact (Complex.nonneg_iff.mp (p.integral_generator_nonneg hm)).1
    | zero => rw [map_zero, Complex.zero_re]
    | add a b _ _ ha hb => rw [map_add, Complex.add_re]; exact add_nonneg ha hb
    | smul r a _ ha =>
      have : r • a = ((r : ℝ) : ℂ) • a := by
        ext z
        rfl
      rw [this, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_nonneg r.coe_nonneg ha
  have hc : IsClosed {g : C(B → Spin N, ℂ) | 0 ≤ (L g).re} :=
    isClosed_Ici.preimage (Complex.continuous_re.comp L.continuous)
  rw [← hL]
  exact closure_minimal (fun g hg => ha g hg) hc hf

theorem dot_mem_nonneg {f g : C(B → Spin N, ℂ)} (hf : f ∈ cone p.generator)
    (hg : g ∈ cone p.generator) : 0 ≤ (dot (prior B N) f g).re :=
  p.integral_mem_nonneg ((cone _).mul_mem (p.star_mem hf) hg)

theorem exponent_mem {β : ℝ} (hβ : 0 ≤ β) (t : B → ℝ) :
    exponent β (fun _ => p.turn) (fun x => (t x : ℂ)) ∈ cone (p.generatorPair (B := B)) := by
  have he : exponent β (fun _ : B => p.turn) (fun x => (t x : ℂ)) =
      (β : ℂ) • ∑ x, ∑ c, (p.weight (t x) c : ℂ) •
        (p.generatorPair (Sum.inl (x, p.swap c)) * p.generatorPair (Sum.inr (x, c))) := by
    ext z
    rw [show z = (z.1, z.2) from rfl, exponent_apply, ContinuousMap.smul_apply, smul_eq_mul]
    congr 1
    rw [ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ContinuousMap.sum_apply, p.link_eq_sum]
    rfl
  rw [he]
  exact smul_mem_cone ((cone _).sum_mem fun x _ => (cone _).sum_mem fun c _ =>
    smul_mem_cone ((cone _).mul_mem (mem_cone _ _) (mem_cone _ _)) (p.weight_nonneg _ _)) hβ

/-- The complex function attached to a real potential. -/
def complexPotential (V : C(B → Spin N, ℝ)) : C(B → Spin N, ℂ) :=
  ⟨fun s => (V s : ℂ), Complex.continuous_ofReal.comp V.continuous⟩

theorem transfer_mem {β : ℝ} (hβ : 0 ≤ β) (t : B → ℝ) {V : C(B → Spin N, ℝ)}
    (hV : complexPotential V ∈ cone (p.generator (B := B))) :
    transfer V (expKernel (exponent β (fun _ => p.turn) fun x => (t x : ℂ))) ∈
      cone (p.generatorPair (B := B)) := by
  have hh : halfWeight V ∈ cone (p.generator (B := B)) := by
    have he : halfWeight V = NormedSpace.exp (((1/2 : ℝ) : ℂ) • complexPotential V) := by
      ext s
      have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((1/2 : ℝ) : ℂ) • complexPotential V)
      have h3 := h2.mapL (ContinuousMap.evalCLM ℂ s)
      have h4 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((1/2 : ℝ) : ℂ) * (V s : ℂ))
      rw [← Complex.exp_eq_exp_ℂ] at h4
      refine Eq.trans ?_ (h4.unique h3)
      change ((Real.exp (V s / 2) : ℝ) : ℂ) = _
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [he]
    exact exp_mem_cone (smul_mem_cone hV (by norm_num))
  have h1 := p.lift_mem true hh
  have h2 := p.lift_mem false hh
  have h3 := exp_mem_cone (p.exponent_mem hβ t)
  rw [← expKernel_eq] at h3
  exact (cone _).mul_mem ((cone _).mul_mem h1 h3) h2

end Pairing

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
