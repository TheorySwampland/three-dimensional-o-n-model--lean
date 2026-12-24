module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! At fine spacings the lattice field uses the floor of the reciprocal
and the full dot-product box sum. Its extension to coarser spacings
does not affect the extracted law or its reconstruction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh

open Critical Filter MeasureTheory QFTInfra.WightmanAxiom StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F G : Spacing → SpinConfiguration 2 → Field 2}

theorem input_at_betaChi : Input (XY.freeState betaChi) := by
  rw [Threshold.betaChi_eq]
  exact input_at_chi

theorem input_of_free {β : ℝ} [IsBoundaryPhase β]
    (hν : IsFreeBoundaryState β ν) : Input ν := by
  have hb := Threshold.state_of_free hν
  exact Input.of_zero (by decide) hb.pos hb.zero hb.stationary hb.gibbs

theorem normalized_of_lattice {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
    (hF : IsLatticeField (varianceUnit ν hg) F) : IsNormalized ν F := by
  refine fun a => ⟨(hF a).1,fun ha σ f => ?_⟩
  apply ((hF a).2 σ f).congr_fun
  intro x
  rw [cell_volume_mul_unit,meshRadius_eq_floor ha]
  rfl

/-- The normalization determines the entire strong-dual field at each
fine spacing, for every configuration at once. -/
theorem normalized_eq (hF : IsNormalized ν F) (hG : IsNormalized ν G)
    {a : Spacing} (ha : a.val ≤ 1) : F a = G a := by
  funext σ
  ext f
  exact ((hF a).2 ha σ f).unique ((hG a).2 ha σ f)

theorem eq_latticeField (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hF : IsNormalized ν F)
    {b : Spacing} (hb : b.val ≤ 1) : F b = latticeField (varianceUnit ν hg) b :=
  normalized_eq hF (normalized_of_lattice (isLatticeField _)) hb

/-- A field fixed before the sequence of lattice spacings is chosen. -/
def Input.field (h : Input ν) : Spacing → SpinConfiguration 2 → Field 2 :=
  latticeField (varianceUnit ν h.positive.twoPoint_nonneg)

theorem Input.lattice (h : Input ν) :
    IsLatticeField (varianceUnit ν h.positive.twoPoint_nonneg) h.field :=
  isLatticeField _

theorem Input.normalized (h : Input ν) : IsNormalized ν h.field :=
  normalized_of_lattice h.lattice

/-- Drop a finite prefix if needed, so that each new value uses precisely
the prescribed normalization. The subsequence indices still refer to
the original mesh. No monotonicity is needed for compactness. -/
theorem Input.arbitrary_mesh (h : Input ν) (hF : IsNormalized ν F)
    (a : ℕ → Spacing) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw 2) (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
      StrictMono k ∧ (∀ j, (a (k j)).val ≤ 1) ∧
      JointMeshLimit ν F (a ∘ k) μ M ∧ IsSpinLimit ν F (a ∘ k) μ M W := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (Tendsto.eventually_le_const zero_lt_one ha)
  let b := fun j => a (j + J)
  obtain ⟨l,μ,M,W,hl,hj,hw⟩ := h.extract h.lattice b (ha.subseq (strictMono_id.add_const J))
  let k := fun j => l j + J
  have hk (j : ℕ) : (a (k j)).val ≤ 1 := hJ _ (Nat.le_add_left _ _)
  have he : (fun j => ν.map (F ((a ∘ k) j))) = fun j => ν.map (h.field ((b ∘ l) j)) :=
    funext fun j => congrArg (fun g => ν.map g) (normalized_eq hF h.normalized (hk j))
  have hc : HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ := by
    rw [he]
    exact hj.convergence
  exact ⟨k,μ,M,W,hl.add_const J,hk,{hj with convergence := hc},{hw with convergence := hc}⟩

/-- A decreasing mesh stays strictly decreasing. All joint estimates,
moments and the reconstructed multiplet share the same indices. -/
theorem Input.strict_mesh (h : Input ν) (hF : IsNormalized ν F)
    (a : ℕ → Spacing) (hd : StrictAnti a) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw 2) (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
      StrictMono k ∧ StrictAnti (a ∘ k) ∧ (∀ j, (a (k j)).val ≤ 1) ∧
      JointMeshLimit ν F (a ∘ k) μ M ∧ IsSpinLimit ν F (a ∘ k) μ M W := by
  obtain ⟨k,μ,M,W,hk,hfine,hj,hw⟩ := h.arbitrary_mesh hF a ha
  exact ⟨k,μ,M,W,hk,hd.comp_strictMono hk,hfine,hj,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh
end
