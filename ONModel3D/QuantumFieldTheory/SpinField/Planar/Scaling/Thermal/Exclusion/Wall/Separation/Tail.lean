module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Margin

/-! Countably many possible changes of label. A finite list of
pairwise rejection tests always suffices at a prescribed accuracy.
No diagonal choice of a chamber code is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter Critical Uniqueness
open scoped Topology Classical
open Chamber (branch)

variable {ι Γ : Type*} {l : Filter ι} {H J W D : ι → Set Site}
  {L : ι → Spin → Γ} {μ : ι → Measure Spin} {g : Γ}

def Tight (l : Filter ι) (L : ι → Spin → Γ) : Prop :=
  ∀ ε > (0:ℝ), ∃ S : Finset Γ, ∀ᶠ i in l, vacuum.real {σ | L i σ ∉ S} < ε

variable [AddCommGroup Γ]

def Refutes (l : Filter ι) (W H J : ι → Set Site) (L : ι → Spin → Γ)
    (μ : ι → Measure Spin) (k : Γ) : Prop :=
  ∃ E : ι → Set Spin, (∀ᶠ i in l, Reads (W i) (E i)) ∧
    Tendsto (fun i => (μ i).real (E i)ᶜ) l (𝓝 0) ∧
    Tendsto (fun i => (branch (H i) (J i) (L i) k).real (E i)) l (𝓝 0)

def TightChange (l : Filter ι) (H J : ι → Set Site) (L : ι → Spin → Γ) : Prop :=
  ∀ ε > (0:ℝ), ∃ S : Finset Γ, ∀ᶠ i in l, (jointDraw (J i)).real
    {z | L i (paste (H i) z) - L i z.1 ∉ S} < ε

theorem TightChange.matching [∀ i, IsFiniteMeasure (μ i)] (ht : TightChange l H J L)
    (hf : ∀ k, k ≠ g → Refutes l W H J L μ k) : Match l W H J L μ g := by
  intro ε hε
  obtain ⟨S,hS⟩ := ht _ (half_pos hε)
  let I := ↥(S.erase g)
  have hh (k : I) := hf k.val (Finset.mem_erase.mp k.property).1
  unfold Refutes at hh
  choose E he h₁ h₂ using hh
  have hr : ∀ᶠ i in l, ∀ k : I, Reads (W i) (E k i) :=
    eventually_all.mpr he
  have ha := tendsto_finsetSum Finset.univ (fun k _ => h₁ k)
  have hb := tendsto_finsetSum Finset.univ (fun k _ => h₂ k)
  rw [Finset.sum_const_zero] at ha hb
  filter_upwards [hS,hr,ha.eventually_lt_const hε,hb.eventually_lt_const (half_pos hε)]
    with i hi hr' ha' hb'
  let B := ⋂ k : I, E k i
  refine ⟨B,⟨MeasurableSet.iInter fun k => (hr' k).1,?_⟩,?_,?_⟩
  · intro σ τ h
    simp only [B,Set.mem_iInter]
    exact forall_congr' fun k => (hr' k).2 σ τ h
  · unfold B
    rw [Set.compl_iInter]
    exact (measureReal_iUnion_fintype_le _).trans_lt ha'
  let R := {z : Spin × Spin | L i (paste (H i) z) - L i z.1 ∉ S}
  let F := fun k : I => paste (H i) ⁻¹' E k i ∩
    {z | L i (paste (H i) z) - L i z.1 = k.val}
  have hu : conflict (H i) (L i) g B ⊆ R ∪ ⋃ k : I, F k := by
    rintro z ⟨hz,hn⟩
    by_cases hs : L i (paste (H i) z) - L i z.1 ∈ S
    · let k : I := ⟨_,Finset.mem_erase.mpr ⟨hn,hs⟩⟩
      exact .inr (Set.mem_iUnion.mpr ⟨k,Set.mem_iInter.mp hz k,rfl⟩)
    exact .inl hs
  have hF (k : I) : (branch (H i) (J i) (L i) k.val).real (E k i) =
      (jointDraw (J i)).real (F k) := by
    rw [Chamber.branch,map_measureReal_apply (paste_measurable _) (hr' k).1,
      measureReal_restrict_apply ((hr' k).1.preimage (paste_measurable _))]
  refine (measureReal_mono hu (measure_ne_top _ _)).trans_lt
    ((measureReal_union_le _ _).trans_lt ?_)
  have hF' : (jointDraw (J i)).real (⋃ k, F k) < ε/2 := by
    refine (measureReal_iUnion_fintype_le F).trans_lt ?_
    exact (Finset.sum_congr rfl fun k _ => (hF k).symm).trans_lt hb'
  exact (add_lt_add hi hF').trans_eq (add_halves ε)

variable [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

theorem Tight.change (ht : Tight l L) (hl : ∀ i, Measurable (L i))
    (hd : ∀ i, DependsOn (L i) (D i)) (hh : ∀ᶠ i in l, D i ∩ H i ⊆ J i) :
    TightChange l H J L := by
  intro ε hε
  obtain ⟨S,hS⟩ := ht _ (half_pos hε)
  refine ⟨(S ×ˢ S).image (fun v => v.1 - v.2),?_⟩
  filter_upwards [hS,hh] with i hi h
  let E := {σ | L i σ ∉ S}
  have he : MeasurableSet E := (hl i S.measurableSet).compl
  let X : Reading := E.indicator 1
  have hx : Valid X := (show Valid (1:Reading) from
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask he
  have hr : Reads (D i) E := by
    refine ⟨he,fun σ τ hs => ?_⟩
    change L i σ ∉ S ↔ L i τ ∉ S
    rw [hd i hs]
  have hd' : DependsOn X (D i) := hr.indicator (fun _ _ _ => rfl)
  have ha : (jointDraw (J i)).real (paste (H i) ⁻¹' E) = vacuum.real E := by
    rw [← map_measureReal_apply (paste_measurable _) he,← integral_indicator_one he,
      ← integral_indicator_one (μ := vacuum) he]
    exact redrawn h hx hd'
  have hb : (jointDraw (J i)).real (Prod.fst ⁻¹' E) = vacuum.real E := by
    rw [← map_measureReal_apply measurable_fst he]
    change (jointDraw (J i)).fst.real E = vacuum.real E
    rw [jointDraw,Measure.fst_compProd]
  refine (measureReal_mono (s₂ := (paste (H i) ⁻¹' E) ∪ (Prod.fst ⁻¹' E)) ?_
    (measure_ne_top _ _)).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  · intro z hz
    by_contra h'
    exact hz (Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨by
      exact Classical.byContradiction fun h₁ => h' (.inl h₁),by
      exact Classical.byContradiction fun h₂ => h' (.inr h₂)⟩,rfl⟩)
  rw [ha,hb]
  exact (add_lt_add hi hi).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
