module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Binary

/-! Sparse records. The information of one reading is paid by the mean square distances of the
one-site readings. The class is closed under the union of independent records and contains
the binary readings. See research/critical-state/work/moderate.md, section 三, items 3–5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {Ω A κ : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [SecondCountableTopology Ω] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ] [DecidableEq κ]

variable {ρ : Measure A} [IsProbabilityMeasure ρ] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : κ → A → Ω → ℝ} {J : Finset κ} {G G' : Ω → ℝ}

section Gap

variable (hf : Kernel ρ f)
include hf

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.post_affine (hG : Continuous G) (t r : ℝ) (x : κ → A) :
    post μ f J (fun ω => t + r * G ω) x = t + r * post μ f J G x := by
  have h1 (ω : Ω) : (t + r * G ω) * joint f J x ω =
      t * (1 * joint f J x ω) + r * (G ω * joint f J x ω) := by ring
  have h2 : moment μ f J (fun ω => t + r * G ω) x =
      t * evidence μ f J x + r * moment μ f J G x := by
    simp only [moment, h1, evidence]
    rw [integral_add ((hf.integrable_section continuous_const x).const_mul t)
      ((hf.integrable_section hG x).const_mul r), integral_const_mul t, integral_const_mul r]
  rw [post, h2, post]
  have := (hf.evidence_pos (μ := μ) (J := J) x).ne'
  field_simp

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.gap_affine (hG : Continuous G) (t r c : ℝ) :
    gap μ ρ f J (fun ω => t + r * G ω) (t + r * c) = r ^ 2 * gap μ ρ f J G c := by
  rw [gap, gap, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hf.post_affine hG]
  ring

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.post_add (hG : Continuous G) (hG' : Continuous G') (x : κ → A) :
    post μ f J (fun ω => G ω + G' ω) x = post μ f J G x + post μ f J G' x := by
  simp only [post, moment, add_mul]
  rw [integral_add (hf.integrable_section hG x) (hf.integrable_section hG' x), add_div]

omit [SecondCountableTopology Ω] [DecidableEq κ] in
theorem Kernel.gap_integrable (hG : Continuous G) (c : ℝ) :
    Integrable (fun x => evidence μ f J x * (post μ f J G x - c) ^ 2)
      (Measure.pi fun _ : κ => ρ) :=
  integrable_continuous (hf.evidence_continuous.mul
    (((hf.post_continuous hG).sub continuous_const).pow 2))

omit [SecondCountableTopology Ω] [DecidableEq κ] in
theorem Kernel.gap_add_le (hG : Continuous G) (hG' : Continuous G') (c c' : ℝ) :
    gap μ ρ f J (fun ω => G ω + G' ω) (c + c') ≤ 2 * gap μ ρ f J G c + 2 * gap μ ρ f J G' c' := by
  have h := integral_add ((hf.gap_integrable (μ := μ) (J := J) hG c).const_mul 2)
    ((hf.gap_integrable (μ := μ) (J := J) hG' c').const_mul 2)
  rw [integral_const_mul, integral_const_mul] at h
  refine le_trans ?_ h.le
  refine integral_mono (hf.gap_integrable (hG.add hG') _)
    (((hf.gap_integrable hG c).const_mul 2).add ((hf.gap_integrable hG' c').const_mul 2))
      fun x => ?_
  have h1 := mul_nonneg (hf.evidence_pos (μ := μ) (J := J) x).le
    (sq_nonneg ((post μ f J G x - c) - (post μ f J G' x - c')))
  simp only [hf.post_add hG hG']
  linarith

end Gap

omit [SecondCountableTopology Ω] [DecidableEq κ] in
/-- The readings of the first record keep their joint law when a second record is added. -/
theorem gap_sum {ι : Type} [Fintype ι] [DecidableEq ι] {g : ι → A → Ω → ℝ}
    (hf : Kernel ρ f) (hG : Continuous G) (c : ℝ) :
    gap μ ρ (Sum.elim f g) (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) G c =
      gap μ ρ f Finset.univ G c := by
  have hp : MeasurePreserving (fun x : κ ⊕ ι → A => fun i => x (.inl i))
      (Measure.pi fun _ => ρ) (Measure.pi fun _ => ρ) :=
    measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi fun _ : κ ⊕ ι => ρ)
  have h1 (F : Ω → ℝ) (x : κ ⊕ ι → A) :
      moment μ (Sum.elim f g) (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) F x =
        moment μ f Finset.univ F fun i => x (.inl i) := by
    simp only [moment, joint, Finset.prod_map]
    rfl
  have hc : Continuous fun x : κ → A =>
      evidence μ f Finset.univ x * (post μ f Finset.univ G x - c) ^ 2 :=
    hf.evidence_continuous.mul (((hf.post_continuous hG).sub continuous_const).pow 2)
  have h2 := integral_map (μ := Measure.pi fun _ : κ ⊕ ι => ρ) hp.measurable.aemeasurable
    (f := fun x : κ → A => evidence μ f Finset.univ x * (post μ f Finset.univ G x - c) ^ 2)
      hc.aestronglyMeasurable
  rw [hp.map_eq] at h2
  simp only [gap, post, evidence, h1]
  exact h2.symm

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  [CompactSpace A] [T2Space A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ]
  [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.sum {ι : Type} {g : ι → A → Ω → ℝ} (hf : Kernel ρ f)
    (hg : Kernel ρ g) : Kernel ρ (Sum.elim f g) where
  continuous i := by
    cases i
    exacts [hf.continuous _, hg.continuous _]
  pos i := by
    cases i
    exacts [hf.pos _, hg.pos _]
  total i := by
    cases i
    exacts [hf.total _, hg.total _]

variable {N : ℕ+} {T : Type} [Fintype T] {ν : Measure (T → Spin N)} [IsProbabilityMeasure ν]
  {F : Spin N → ℝ} {S : Set (Spin N → ℝ)} {K δ u v : ℝ} {s : A → ℝ}

/-- A record of strength `u` for the one-site readings in `S`. -/
def Sparse (ν : Measure (T → Spin N)) (ρ : Measure A) (S : Set (Spin N → ℝ)) {ι : Type}
    [Fintype ι] (f : ι → A → (T → Spin N) → ℝ) (K δ u : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (g : κ → A → (T → Spin N) → ℝ) (m : ℝ), 0 ≤ m →
    Kernel ρ g → (∀ F ∈ S, ∑ x, gap ν ρ g Finset.univ (fun ω => F (ω x)) (∫ ω, F (ω x) ∂ν) ≤
      Fintype.card T * m) → ∑ i, ∫ a, gap ν ρ g Finset.univ (f i a) (single ν f i a) ∂ρ ≤
        K * (u * (Fintype.card T * (m + δ)))

omit [CompactSpace A] [T2Space A] [BorelSpace A] [SecondCountableTopology A]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
theorem Sparse.sum {ι ι' : Type} [Fintype ι] [Fintype ι'] {f : ι → A → (T → Spin N) → ℝ}
    {g : ι' → A → (T → Spin N) → ℝ} (hf : Sparse ν ρ S f K δ u) (hg : Sparse ν ρ S g K δ v) :
    Sparse ν ρ S (Sum.elim f g) K δ (u + v) := by
  intro κ _ _ e m hm he h
  rw [Fintype.sum_sum_type]
  have h1 := add_le_add (hf κ e m hm he h) (hg κ e m hm he h)
  refine h1.trans_eq ?_
  ring

/-- One binary reading of `F` at every site. -/
def probe (s : A → ℝ) (l : ℝ) (F : Spin N → ℝ) (t : T) (a : A) (ω : T → Spin N) : ℝ :=
  1 + s a * (l * F (ω t))

omit [CompactSpace A] [T2Space A] [BorelSpace A] [SecondCountableTopology A]
  [IsProbabilityMeasure ρ] in
theorem Fair.abs_le (hs : Fair ρ s) (a : A) : |s a| ≤ 1 := by
  have h := hs.square a
  rw [← abs_mul_abs_self] at h
  nlinarith [abs_nonneg (s a)]

omit [Fintype T] [CompactSpace A] [T2Space A] [BorelSpace A] [SecondCountableTopology A]
  [IsProbabilityMeasure ρ] in
theorem probe_ge (hs : Fair ρ s) {l : ℝ} (hl : ∀ s, |l * F s| ≤ 1 / 2) (t : T) (a : A)
    (ω : T → Spin N) : 1 / 2 ≤ probe s l F t a ω := by
  have h1 : |s a * (l * F (ω t))| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs.abs_le a)).trans (hl _)
  rw [probe]
  linarith [(abs_le.mp h1).1]

omit [Fintype T] [T2Space A] [SecondCountableTopology A] in
theorem kernel_probe (hs : Fair ρ s) (hF : Continuous F) {l : ℝ} (hl : ∀ s, |l * F s| ≤ 1 / 2) :
    Kernel ρ (probe (T := T) s l F) where
  continuous t := continuous_const.add ((hs.continuous.comp continuous_fst).mul
    (continuous_const.mul (hF.comp ((continuous_apply t).comp continuous_snd))))
  pos t a ω := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (probe_ge hs hl t a ω)
  total t ω := by
    simp only [probe]
    rw [integral_add (integrable_const _) ((integrable_continuous hs.continuous).mul_const _),
      integral_mul_const, hs.mean]
    simp

omit [CompactSpace A] [T2Space A] [BorelSpace A] [SecondCountableTopology A] in
theorem sparse_probe (hs : Fair ρ s) (hF : Continuous F) (hS : F ∈ S) (l : ℝ) (hK : 1 ≤ K)
    (hδ : 0 ≤ δ) : Sparse ν ρ S (probe (T := T) s l F) K δ (l ^ 2) := by
  intro κ _ _ g m hm hg h
  have h1 (t : T) (a : A) : gap ν ρ g Finset.univ (probe s l F t a)
      (single ν (probe s l F) t a) =
        l ^ 2 * gap ν ρ g Finset.univ (fun ω => F (ω t)) (∫ ω, F (ω t) ∂ν) := by
    have hc : Continuous fun ω : T → Spin N => F (ω t) := hF.comp (continuous_apply t)
    have h2 : single ν (probe s l F) t a = 1 + (s a * l) * ∫ ω, F (ω t) ∂ν := by
      simp only [single, probe, ← mul_assoc]
      rw [integral_add (integrable_const _) ((integrable_continuous hc).const_mul _),
        integral_const_mul]
      simp
    have h3 : probe s l F t a = fun ω => 1 + (s a * l) * F (ω t) := by
      funext ω
      rw [probe, mul_assoc]
    rw [h2, h3, hg.gap_affine hc, mul_pow, pow_two (s a), hs.square, one_mul]
  simp only [h1, integral_const, probReal_univ, one_smul, ← Finset.mul_sum]
  have h4 : 0 ≤ l ^ 2 * (Fintype.card T * (m + δ)) := by positivity
  refine le_trans ?_ (le_mul_of_one_le_left h4 hK)
  refine (mul_le_mul_of_nonneg_left (h F hS) (sq_nonneg l)).trans ?_
  gcongr
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
