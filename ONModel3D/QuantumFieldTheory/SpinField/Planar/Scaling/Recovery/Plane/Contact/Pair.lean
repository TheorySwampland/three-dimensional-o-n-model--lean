module

public import UniqueCFT.Entropy.Kosaki.ProductSigma

/-! Interchange a decreasing intersection with a join using only
absolute continuity of the joint law with respect to the product.
No lower bounds for probabilities of pairs are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Filter Set MeasureTheory Submodule
open UniqueCFT.Entropy.Kosaki (lpMeas_prod_iInf prod_sigma_mono)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Dominated (μ : Measure Ω) (M L : MeasurableSpace Ω) : Prop :=
  ∀ S : Set (Ω × Ω), MeasurableSet[M.prod L] S →
    (@Measure.prod Ω Ω mΩ mΩ μ μ) S = 0 → μ ((fun ω => (ω, ω)) ⁻¹' S) = 0

omit mΩ in
private theorem diagonal (M L : MeasurableSpace Ω) :
    (M.prod L).comap (fun ω : Ω => (ω, ω)) = M ⊔ L := by
  simpa only [MeasurableSpace.comap_id,id_eq] using
    (MeasurableSpace.comap_prodMk (mβ := M) (mγ := L) (id : Ω → Ω) id)

variable {m l : ℕ → MeasurableSpace Ω}

omit mΩ in
theorem product_event (h : Antitone m) (g : Antitone l)
    {s : Set Ω} (hs : MeasurableSet[⨅ k, m k ⊔ l k] s) :
    ∃ S : Set (Ω × Ω), (∀ j, MeasurableSet[(m j).prod (l j)] S) ∧
      (fun ω => (ω, ω)) ⁻¹' S = s := by
  have he (k : ℕ) : ∃ T : Set (Ω × Ω), MeasurableSet[(m k).prod (l k)] T ∧
      (fun ω => (ω, ω)) ⁻¹' T = s := by
    rw [← MeasurableSpace.measurableSet_comap,diagonal]
    exact MeasurableSpace.measurableSet_iInf.mp hs k
  choose T hT ht using he
  let S := ⋃ n : ℕ, ⋂ k ≥ n, T k
  refine ⟨S,?_,?_⟩
  · intro j
    have eq : S = ⋃ n : ℕ, ⋂ k ≥ max j n, T k := by
      ext ω
      simp only [S,mem_iUnion,mem_iInter]
      exact ⟨fun ⟨n,hn⟩ => ⟨n,fun k hk => hn k ((le_max_right j n).trans hk)⟩,
        fun ⟨n,hn⟩ => ⟨max j n,hn⟩⟩
    rw [eq]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun hk => ?_
    have hx := (le_max_left j n).trans hk
    exact prod_sigma_mono (h hx) (g hx) _ (hT k)
  ext ω
  change ω ∈ (fun ω => (ω,ω)) ⁻¹' (⋃ n : ℕ, ⋂ k ≥ n, T k) ↔ _
  simp only [preimage_iUnion,preimage_iInter,ht,mem_iUnion,mem_iInter]
  exact ⟨fun ⟨n,hn⟩ => hn n le_rfl,fun hω => ⟨0,fun _ _ => hω⟩⟩

theorem project_event (hm : ∀ k, m k ≤ mΩ) (hl : ∀ k, l k ≤ mΩ)
    (h : Antitone m) (g : Antitone l) (hd : Dominated μ (m 0) (l 0))
    {s : Set Ω} (hs : MeasurableSet[⨅ k, m k ⊔ l k] s) :
    ∃ t : Set Ω, MeasurableSet[(⨅ k, m k) ⊔ (⨅ k, l k)] t ∧ s =ᵐ[μ] t := by
  obtain ⟨S,hS,rfl⟩ := product_event h g hs
  let p (k : ℕ) := prod_sigma_mono (hm k) (hl k)
  let v := indicatorConstLp 2 (p 0 _ (hS 0)) (measure_ne_top (μ.prod μ) S) (1 : ℝ)
  have hv : v ∈ lpMeas ℝ ℝ ((⨅ k, m k).prod (⨅ k, l k)) 2 (μ.prod μ) := by
    rw [← lpMeas_prod_iInf μ μ hm hl h g,Submodule.mem_iInf]
    exact fun k => mem_lpMeas_indicatorConstLp (p k) (hS k) _
  obtain ⟨f,hf,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hv
  let Z := S.indicator (fun _ => (1 : ℝ))
  have he' : Z =ᵐ[μ.prod μ] f :=
    (show ⇑v =ᵐ[μ.prod μ] Z from indicatorConstLp_coeFn).symm.trans he
  have hz : Measurable[(m 0).prod (l 0)] Z :=
    measurable_const.indicator (hS 0)
  have hx : f ∘ (fun ω => (ω, ω)) =ᵐ[μ] Z ∘ (fun ω => (ω, ω)) := by
    rw [EventuallyEq,ae_iff]
    exact hd {p | ¬ f p = Z p}
      (measurableSet_eq_fun (hf.measurable.mono
        (prod_sigma_mono (iInf_le m 0) (iInf_le l 0)) le_rfl) hz).compl
      (ae_iff.mp he'.symm)
  refine ⟨{ω | f (ω, ω) = 1},?_,?_⟩
  · rw [← diagonal]
    exact (measurableSet_eq_fun hf.measurable measurable_const).preimage
      (Measurable.of_comap_le le_rfl)
  filter_upwards [hx] with ω hw
  change (ω, ω) ∈ S ↔ f (ω, ω) = 1
  change f (ω, ω) = Z (ω, ω) at hw
  rw [hw]
  by_cases hω : (ω,ω) ∈ S <;> simp [Z,hω]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
