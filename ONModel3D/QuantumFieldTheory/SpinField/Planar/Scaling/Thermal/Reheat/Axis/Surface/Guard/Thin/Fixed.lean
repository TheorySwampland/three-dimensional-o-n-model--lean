module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Covariance of a fixed magnetic event with tests on a separated
union of cubes. The coupling records all lattice fields on one space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Faint

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Recovery Recovery.Block
open Recovery.Cell (Row read)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Strong.Mesh (field)
open Recovery.Block.Unit (Rectangular)
open Recovery.Block.Joint (Test unit_memLp mean_of_square project_pair)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint (flag flag_mem flag_measurable mean_le_root)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {u : ℕ → Length.Band} {S : LatticeFamily}
    {z a : ℕ → Spacing} {μ : FieldLaw 2} {b : ℕ → Cut}
    {D : Set (Point 2)} {j : ℕ}

theorem fixed (hS : IsRawField S) (h : Reheat.Realization S u a z μ) (hb : Generates D μ b)
    {I : Type} [Fintype I] {C : I → Set (Point 2)} (hd : ∀ i, Rectangular (C i))
    (he : Pairwise fun i k => Disjoint (closure (C i)) (closure (C k)))
    (r : Row j) {η : ℝ} (hη : 0 < η) :
    let X := fun ω : Field 2 => flag r (read b j ω)
    ∀ᶠ n in atTop, ∀ f : Ω → ℝ, Measurable f → (∀ σ, f σ ∈ Set.Icc (0:ℝ) 1) →
      DependsOn f (location (a n) ⁻¹' ⋃ i, C i) →
        |(∫ σ, f σ * X (field S (fun _ => z n) (a n) σ) ∂(XY.freeState (u n)).toMeasure) -
          (∫ σ, f σ ∂(XY.freeState (u n)).toMeasure) * ∫ σ, X (field S (fun _ => z n) (a n) σ) ∂(XY.freeState (u n)).toMeasure| ≤
        Real.sqrt (∫ ω, ((μ.toMeasure[X | info (⋃ i, C i)]) ω -
          ∫ η, X η ∂μ.toMeasure)^2 ∂μ.toMeasure) + η := by
  intro X
  obtain ⟨ρ,hρ,π,G,d⟩ := Surface.exists_realization hS h
  have hp (n) := (d.mesh n).measurable
  have hl (n) := (d.mesh n).map_eq
  have hG := d.field.measurable
  have hg := d.field.map_eq
  have ht := d.limit
  have hf (n) : Measurable (field S (fun _ => z n) (a n)) := (lattice_scaled hS (fun _ => z n) (a n)).1
  let Z (n : ℕ) (σ : Ω) := X (field S (fun _ => z n) (a n) σ)
  have hXm : Measurable X := flag_measurable b r
  have hZm (n) : Measurable (Z n) := hXm.comp (hf n)
  have hXi (ω) : X ω ∈ Set.Icc (0:ℝ) 1 := flag_mem _ _
  have hπ (n) : MeasurePreserving (π n) ρ (XY.freeState (u n)).toMeasure := ⟨hp n,hl n⟩
  have hG' : MeasurePreserving G ρ μ.toMeasure := ⟨hG,hg⟩
  have hx := Union.Coupling.row_of_tests (F := fun n ξ => field S (fun _ => z n) (a n) (π n ξ))
    (fun n => (hf n).comp (hp n)) hG hg hb (fun i => ht (b i).test) j (flag r)
  have hX₂ : MemLp X 2 μ.toMeasure := unit_memLp hXm hXi
  have hZ₂ (n) : MemLp (Z n) 2 (XY.freeState (u n)).toMeasure := unit_memLp (hZm n) fun _ => hXi _
  have hs := Opening.Block.Union.strong hS h hd he hp hl hG hg ht hX₂ hZ₂ hx
  let T (n : ℕ) := (XY.freeState (u n)).toMeasure[Z n | ⨆ i, Cell.information (location (a n) ⁻¹' C i)]
  let P := μ.toMeasure[X | info (⋃ i, C i)]
  have hT₂ (n) : MemLp (T n) 2 (XY.freeState (u n)).toMeasure := (hZ₂ n).condExp one_le_two
  have hP₂ : MemLp P 2 μ.toMeasure := hX₂.condExp one_le_two
  have h₁ := mean_of_square (f := fun n => Z n ∘ π n) (g := X ∘ G)
    (fun n => (hZ₂ n).comp_measurePreserving (hπ n)) (hX₂.comp_measurePreserving hG') hx
  have h₂ := mean_of_square (f := fun n => T n ∘ π n) (g := P ∘ G)
    (fun n => (hT₂ n).comp_measurePreserving (hπ n)) (hP₂.comp_measurePreserving hG') hs
  filter_upwards [h₁.eventually_lt_const (half_pos hη),h₂.eventually_lt_const (half_pos hη)]
    with n hn₁ hn₂ f hfm hf' hfd
  have hm := Union.information_le fun i => location (a n) ⁻¹' C i
  have hfm' : Measurable[⨆ i, Cell.information (location (a n) ⁻¹' C i)] f := by
    rw [Union.information,← Set.preimage_iUnion]
    exact Cell.measurable_local hfm hfd
  let e := ∫ σ, Z n σ ∂(XY.freeState (u n)).toMeasure
  let x := ∫ ω, X ω ∂μ.toMeasure
  have hfi := (Test.of_mem (ρ := (XY.freeState (u n)).toMeasure) hfm hf').integrable
  have hTi : Integrable (T n) (XY.freeState (u n)).toMeasure := integrable_condExp
  have hTm : Measurable (T n) := stronglyMeasurable_condExp.measurable.mono hm le_rfl
  have hPm : Measurable P := stronglyMeasurable_condExp.measurable.mono (info_le _) le_rfl
  have hfb : ∀ᵐ σ ∂(XY.freeState (u n)).toMeasure, ‖f σ‖ ≤ 1 := .of_forall fun σ =>
    (Real.norm_of_nonneg (hf' σ).1).trans_le (hf' σ).2
  have hTf : Integrable (fun σ => T n σ * f σ) (XY.freeState (u n)).toMeasure :=
    hTi.mul_bdd hfm.aestronglyMeasurable hfb
  have hpair : (∫ σ, f σ * Z n σ ∂(XY.freeState (u n)).toMeasure) = ∫ σ, T n σ * f σ ∂(XY.freeState (u n)).toMeasure := by
    simp_rw [mul_comm (f _)]
    exact project_pair hm (Test.of_mem (hZm n) fun _ => hXi _) (Test.of_mem hfm hf') hfm'
  have hdiff : (∫ σ, f σ * Z n σ ∂(XY.freeState (u n)).toMeasure) - (∫ σ, f σ ∂(XY.freeState (u n)).toMeasure) * e =
      ∫ σ, (T n σ - e) * f σ ∂(XY.freeState (u n)).toMeasure := by
    simp_rw [sub_mul]
    rw [hpair,integral_sub hTf (hfi.const_mul e),integral_const_mul,mul_comm e]
  have hb₁ : |∫ σ, (T n σ - e) * f σ ∂(XY.freeState (u n)).toMeasure| ≤ ∫ σ, |T n σ - e| ∂(XY.freeState (u n)).toMeasure := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hTi.sub (integrable_const e)).abs (.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf' σ).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf' σ).2
  have hb₂ : (∫ σ, |T n σ - e| ∂(XY.freeState (u n)).toMeasure) = ∫ ξ, |T n (π n ξ) - e| ∂ρ := by
    rw [← hl n]
    exact integral_map (hp n).aemeasurable (hTm.sub measurable_const).abs.aestronglyMeasurable
  have i₁ : Integrable (T n ∘ π n) ρ :=
    ((hT₂ n).comp_measurePreserving (hπ n)).integrable one_le_two
  have i₂ : Integrable (P ∘ G) ρ := (hP₂.comp_measurePreserving hG').integrable one_le_two
  have i₃ : Integrable (Z n ∘ π n) ρ :=
    ((hZ₂ n).comp_measurePreserving (hπ n)).integrable one_le_two
  have i₄ : Integrable (X ∘ G) ρ := (hX₂.comp_measurePreserving hG').integrable one_le_two
  have hex : |x - e| ≤ ∫ ξ, |Z n (π n ξ) - X (G ξ)| ∂ρ := by
    have he' : e = ∫ ξ, Z n (π n ξ) ∂ρ := by
      unfold e
      rw [← hl n]
      exact integral_map (hp n).aemeasurable (hZm n).aestronglyMeasurable
    have hx' : x = ∫ ξ, X (G ξ) ∂ρ := by
      unfold x
      rw [← hg]
      exact integral_map hG.aemeasurable hXm.aestronglyMeasurable
    have hh := integral_sub i₃ i₄
    simp only [Function.comp_apply] at hh
    rw [abs_sub_comm,he',hx',← hh]
    exact abs_integral_le_integral_abs
  have hroot : (∫ ξ, |P (G ξ) - x| ∂ρ) ≤ Real.sqrt (∫ ω, (P ω - x)^2 ∂μ.toMeasure) := by
    have hh : (∫ ω, |P ω - x| ∂μ.toMeasure) = ∫ ξ, |P (G ξ) - x| ∂ρ := by
      rw [← hg]
      exact integral_map hG.aemeasurable (hPm.sub measurable_const).abs.aestronglyMeasurable
    rw [← hh]
    exact mean_le_root (hP₂.sub (memLp_const x))
  have hsum : (∫ ξ, |T n (π n ξ) - e| ∂ρ) ≤
      (∫ ξ, |T n (π n ξ) - P (G ξ)| ∂ρ) + (∫ ξ, |P (G ξ) - x| ∂ρ) + |x - e| := by
    have j₁ : Integrable (fun ξ => |T n (π n ξ) - P (G ξ)|) ρ := (i₁.sub i₂).abs
    have j₂ : Integrable (fun ξ => |P (G ξ) - x|) ρ := (i₂.sub (integrable_const x)).abs
    have hh := integral_mono (μ := ρ) (i₁.sub (integrable_const e)).abs
      ((j₁.fun_add j₂).fun_add (integrable_const |x - e|)) fun ξ =>
        (abs_sub_le (T n (π n ξ)) (P (G ξ)) e).trans
          ((add_le_add_right (abs_sub_le (P (G ξ)) x e) _).trans_eq (add_assoc _ _ _).symm)
    rw [integral_add (j₁.fun_add j₂) (integrable_const _),integral_add j₁ j₂,integral_const,
      probReal_univ,one_smul] at hh
    exact hh
  change |(∫ σ, f σ * Z n σ ∂(XY.freeState (u n)).toMeasure) - (∫ σ, f σ ∂(XY.freeState (u n)).toMeasure) * e| ≤
    Real.sqrt (∫ ω, (P ω - x)^2 ∂μ.toMeasure) + η
  rw [hdiff]
  refine hb₁.trans ?_
  rw [hb₂]
  simp only [Function.comp_apply] at hn₁ hn₂
  linarith only [hsum,hroot,hex,hn₁,hn₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Faint
