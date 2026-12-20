module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyCharge

/-! Comparing the fixed and free boundary partition functions. The two
integrands agree bond by bond away from the layer `Λ ∖ U`. Each of the
at most six incident bonds per boundary site costs at most `2β` in the
exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {Λ U : Finset Site} {β : ℝ}

def boundaryBonds (Λ U : Finset Site) : Finset ↥(internalBonds Λ) :=
  Finset.univ.filter fun e => e.val ∉ internalBonds U

theorem mem_boundaryBonds {e : ↥(internalBonds Λ)} :
    e ∈ boundaryBonds Λ U ↔ e.val ∉ internalBonds U := by
  simp [boundaryBonds]

theorem boundaryBonds_incident {e : ↥(internalBonds Λ)} (he : e ∈ boundaryBonds Λ U) :
    e.val ∈ incidentBonds (Λ \ U) := by
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  by_cases hu : e.val.1 ∈ U
  · have hn : target e.val ∉ U :=
      fun ht => mem_boundaryBonds.mp he (mem_internal.mpr ⟨hu,ht⟩)
    exact mem_incident.mpr (.inr (Finset.mem_sdiff.mpr ⟨hy,hn⟩))
  · exact mem_incident.mpr (.inl (Finset.mem_sdiff.mpr ⟨hx,hu⟩))

theorem card_incident_le (S : Finset Site) : (incidentBonds S).card ≤ 6 * S.card := by
  unfold incidentBonds
  dsimp only
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add le_rfl Finset.card_image_le).trans ?_)
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  omega

theorem card_boundaryBonds_le (Λ U : Finset Site) :
    (boundaryBonds Λ U).card ≤ 6 * (Λ \ U).card := by
  have hs : (boundaryBonds Λ U).map (internalEmbedding Λ) ⊆ incidentBonds (Λ \ U) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
    exact boundaryBonds_incident hi
  have hc := Finset.card_le_card hs
  rw [Finset.card_map] at hc
  exact hc.trans (card_incident_le _)

theorem inner_subset (h : incidentBonds U ⊆ internalBonds Λ) : U ⊆ Λ := by
  intro x hx
  have he : (x,0) ∈ incidentBonds U := mem_incident.mpr (.inl hx)
  exact (mem_internal.mp (h he)).1

theorem fixedPartition_self (β : ℝ) (Λ : Finset Site) :
    fixedPartition β Λ Λ = freePartition β Λ := by
  have he := partition_internal .red β (Finset.Subset.refl Λ)
  rw [interaction_internal] at he
  exact he

theorem regionCharge_restrict (h : U ⊆ Λ) {e : ↥(internalBonds Λ)}
    (he : e.val ∈ internalBonds U) (y : ↥Λ → Circle) :
    regionCharge Λ U e (Finset.restrict₂ (π := fun _ => Circle) h y) =
      regionCharge Λ Λ e y := by
  obtain ⟨hx,hy⟩ := mem_internal.mp he
  let x := Finset.restrict₂ (π := fun _ => Circle) h y
  change inside U e.val.1 x / inside U (target e.val) x =
    inside Λ e.val.1 y / inside Λ (target e.val) y
  rw [inside_apply U hx,inside_apply U hy,inside_apply Λ (h hx),inside_apply Λ (h hy)]
  rfl

theorem angleWeight_boundary_le (hβ : 0 ≤ β) (h : U ⊆ Λ) (y : ↥Λ → Circle) :
    angleWeight (regionCharge Λ U) (fun _ => β) 1 (Finset.restrict₂ (π := fun _ => Circle) h y) ≤
      Real.exp (12 * β * (Λ \ U).card) * angleWeight (regionCharge Λ Λ) (fun _ => β) 1 y := by
  let x := Finset.restrict₂ (π := fun _ => Circle) h y
  let F := fun e => β * re (regionCharge Λ U e x)
  let G := fun e => β * re (regionCharge Λ Λ e y)
  have hz (e) (_ : e ∈ Finset.univ) (he : e ∉ boundaryBonds Λ U) : F e - G e = 0 := by
    have hi : e.val ∈ internalBonds U := not_not.mp (mt mem_boundaryBonds.mpr he)
    exact sub_eq_zero.mpr (congrArg (fun v => β * re v) (regionCharge_restrict h hi y))
  have hv (z : Circle) : |β * re z| ≤ β := by
    rw [abs_mul,abs_of_nonneg hβ]
    exact mul_le_of_le_one_right hβ ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))
  have hd (e) : F e - G e ≤ 2 * β := by
    have hu : F e ≤ β := (abs_le.mp (hv _)).2
    have hl : -β ≤ G e := (abs_le.mp (hv _)).1
    exact (sub_le_sub hu hl).trans_eq (by ring)
  simp only [angleWeight,Pi.one_apply,mul_one,← Real.exp_add,Real.exp_le_exp]
  change (∑ e, F e) ≤ 12 * β * (Λ \ U).card + ∑ e, G e
  rw [← sub_le_iff_le_add,← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ _) hz]
  calc
    _ ≤ ∑ _ ∈ boundaryBonds Λ U, 2 * β := Finset.sum_le_sum fun e _ => hd e
    _ = ((boundaryBonds Λ U).card : ℝ) * (2 * β) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 6 * ((Λ \ U).card : ℝ) * (2 * β) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_boundaryBonds_le Λ U)
        (mul_nonneg zero_le_two hβ)
    _ = _ := by ring

theorem fixedPartition_le (hβ : 0 ≤ β) (h : U ⊆ Λ) :
    fixedPartition β Λ U ≤ Real.exp (12 * β * (Λ \ U).card) * freePartition β Λ := by
  have he : product ↥U = (product ↥Λ).map (Finset.restrict₂ (π := fun _ => Circle) h) :=
    isProjectiveMeasureFamily_pi (fun _ : Site => XY.uniform) Λ U h
  have hc := continuous_angleWeight (regionCharge Λ U) (fun _ => β) 1
  have hi := (hc.comp (Finset.continuous_restrict₂ (A := fun _ => Circle) h)).integrable_of_hasCompactSupport
    (μ := product ↥Λ) (.of_compactSpace _)
  have hj := (continuous_angleWeight (regionCharge Λ Λ) (fun _ => β) 1).integrable_of_hasCompactSupport
    (μ := product ↥Λ) (.of_compactSpace _)
  rw [← fixedPartition_self β Λ,fixedPartition,fixedPartition,partition,partition,he,
    integral_map (Finset.measurable_restrict₂ (X := fun _ => Circle) h).aemeasurable
      hc.aestronglyMeasurable,← integral_const_mul]
  exact integral_mono hi (hj.const_mul _) (angleWeight_boundary_le hβ h)

theorem fixedPartition_sq_le (hβ : 0 ≤ β) (h : U ⊆ Λ) :
    fixedPartition β Λ U ^ 2 ≤ Real.exp (24 * β * (Λ \ U).card) * freePartition β Λ ^ 2 := by
  refine (pow_le_pow_left₀ (fixedPartition_pos _ _ _).le (fixedPartition_le hβ h) 2).trans_eq ?_
  rw [mul_pow,pow_two (Real.exp _),← Real.exp_add]
  congr 2
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
