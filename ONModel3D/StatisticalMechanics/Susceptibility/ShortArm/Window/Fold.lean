module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Definition
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Basic
public import ONModel3D.StatisticalMechanics.ExternalField.Separation.Result

/-! A small real box of Laplace parameters identifies the environment
seen by the sign system. Its radius may depend on the window, and the
chosen volume may also depend on the individual Laplace parameter. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window

open Filter MeasureTheory
open ExternalField (unit Profile windowTest fieldResample IsFieldGibbs isFieldGibbs_iff
  continuous_fieldResample)
open ExternalField.Separation (cap Slot spread spread_axis spread_outside spread_mem
  windowTest_spread penalized_apply coordinate coordinate_separates folded
  difference difference_apply)
open QuantumFieldTheory.SpinField.Critical.Replacement (positive continuous_positive)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {S : Finset Site}

theorem common (hμ : IsFieldGibbs β (unit j) h μ) (hν : IsFieldGibbs β (unit j) h ν)
    (F : C(SpinConfiguration N, ℝ))
    (ho : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ τ τ' : SpinConfiguration N,
      |fieldResample β (unit j) h (box R) F τ - fieldResample β (unit j) h (box R) F τ'| ≤ ε) :
    (∫ σ, F σ ∂μ.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R,hR⟩ := ho ε hε
  let G := fieldResample β (unit j) h (box R) F
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) : Integrable G ρ.toMeasure :=
    (continuous_fieldResample ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (σ) : ‖G σ - ∫ τ, G τ ∂ν.toMeasure‖ ≤ ε := by
    have ht := norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
      (f := fun τ => G σ - G τ) (.of_forall (hR σ))
    rwa [integral_sub (integrable_const _) (hi ν),integral_const,probReal_univ,one_smul,mul_one] at ht
  have ht := norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
    (f := fun σ => G σ - ∫ τ, G τ ∂ν.toMeasure) (.of_forall hb)
  rw [integral_sub (hi μ) (integrable_const _),integral_const,probReal_univ,one_smul,mul_one] at ht
  rw [zero_add,dist_eq_norm,isFieldGibbs_iff.mp hμ (box R) F,isFieldGibbs_iff.mp hν (box R) F]
  exact ht

private theorem unpinned (x : Slot a S → ℝ) (σ : SpinConfiguration N) :
    windowTest S (spread x) 0 σ = PhaseDiagram.Laplace.test coordinate x (folded a S σ) := by
  have hz : spread (fun _ : Slot a S => (0:ℝ)) = 0 := by
    funext s i
    simp [spread]
  simpa only [hz,penalized_apply,PhaseDiagram.Laplace.test_apply,zero_mul,sub_zero] using
    windowTest_spread x 0 σ

theorem Laplace.fold (hl : Laplace β a j h) (hμ : IsFieldGibbs β (unit j) h μ)
    (hν : IsFieldGibbs β (unit j) h ν) :
    μ.map (positive (unit a)) = ν.map (positive (unit a)) := by
  apply ext_of_observe
  intro S F
  obtain ⟨r,hr,h⟩ := hl S
  have hd : difference a S μ ν = 0 := by
    refine PhaseDiagram.Laplace.eq_zero hr coordinate_separates fun x hx => ?_
    have hs := h (spread x) (fun s hs => spread_outside x hs) (spread_axis x)
      (spread_mem x ⟨le_rfl,hr.le⟩ hx)
    have he := common hν hμ (windowTest S (spread x) 0) hs
    rw [difference_apply,sub_eq_zero]
    simpa only [unpinned] using he
  let f : C(↥(cap a S),ℝ) := F.comp ⟨Subtype.val,continuous_subtypeVal⟩
  have he := DFunLike.congr_fun hd f
  rw [difference_apply,zero_apply,sub_eq_zero] at he
  have hm (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ σ, observe F σ ∂(ρ.map (positive (unit a))).toMeasure) =
        ∫ σ, f (folded a S σ) ∂ρ.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_positive _).measurable.aemeasurable
        (observe F).continuous.aestronglyMeasurable]
    rfl
  rw [hm,hm,he]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window
