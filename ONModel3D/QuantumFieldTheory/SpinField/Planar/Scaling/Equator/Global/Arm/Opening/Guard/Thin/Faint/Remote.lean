module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Tests near a segment against all tests far away

The prediction of any far test from the spins in one cube is a function of
finitely many magnetic bits. The bits are fixed before the segment is
covered, so each of their events is nearly independent of the spins in a
thin neighbourhood of the segment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Recovery Recovery.Block
open Recovery.Cell (Row read information)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Recovery.Strong.Mesh (field)
open Recovery.Block.Unit (Rectangular)
open Recovery.Block.Joint (Test unit_memLp project_pair)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {D E : Set (Point 2)}

/-- A smaller region predicts a field observation with smaller deviation. -/
theorem deviation_mono {U V : Set (Point 2)} (h : U ⊆ V) {X : Field 2 → ℝ}
    (hX : MemLp X 2 μ.toMeasure) (x : ℝ) :
    (∫ ω, ((μ.toMeasure[X | info U]) ω - x)^2 ∂μ.toMeasure) ≤
      ∫ ω, ((μ.toMeasure[X | info V]) ω - x)^2 ∂μ.toMeasure := by
  have hc := Strong.Extension.contraction (μ := μ.toMeasure) (info U)
    (X := μ.toMeasure[X | info V]) (Y := fun _ => x) (hX.condExp one_le_two) (memLp_const x)
  rw [condExp_const (info_le U)] at hc
  refine Eq.trans_le (integral_congr_ae ?_) hc
  filter_upwards [condExp_condExp_of_le (μ := μ.toMeasure) (f := X) (info_mono h) (info_le V)]
    with ω hω
  rw [hω]

theorem remote (hν : IsFreeBoundaryState betaChi ν) (hg : Germ ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hD : Rectangular D)
    (hE : Disjoint (closure D) (closure E)) (p q : Point 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℝ, 0 < w ∧ ∀ (I : Type) [Fintype I] (C : I → Set (Point 2)),
      (∀ i, Rectangular (C i)) →
      (Pairwise fun i k => Disjoint (closure (C i)) (closure (C k))) →
      (⋃ i, C i) ⊆ Metric.thickening w (segment ℝ p q) →
      ∀ᶠ n in atTop, ∀ P Q : Finset Site, (P : Set Site) ⊆ location (a n) ⁻¹' D →
        (P : Set Site) ⊆ location (a n) ⁻¹' ⋃ i, C i → (Q : Set Site) ⊆ location (a n) ⁻¹' E →
          Weak ν P Q δ := by
  classical
  obtain ⟨b,hb⟩ := Block.generates D μ
  have hone := Distance.separated hν hS ha h hμ hD hb hE
  obtain ⟨j,hj⟩ := (hone ((δ/4)^2) (by positivity)).exists
  let N : ℝ := Fintype.card (Row j)
  let η := δ / (8*(N+1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hη : 0 < η := by positivity
  let X (r : Row j) (ω : Field 2) := flag r (read b j ω)
  have hX (r) : Measurable (X r) := flag_measurable b r
  have hX' (r ω) : X r ω ∈ Set.Icc (0:ℝ) 1 := flag_mem _ _
  have hw : ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ r : Row j,
      (∫ ω, ((μ.toMeasure[X r | info (Metric.thickening w (segment ℝ p q))]) ω -
        ∫ η, X r η ∂μ.toMeasure)^2 ∂μ.toMeasure) < η^2 :=
    eventually_all.mpr fun r => (hg S z a μ hS ha h hμ p q (X r) (hX r) (hX' r)).eventually_lt_const
      (pow_pos hη 2)
  obtain ⟨w,hw,hw₀⟩ := (hw.and self_mem_nhdsWithin).exists
  refine ⟨w,hw₀,fun I _ C hd he hC => ?_⟩
  have hf := eventually_all.mpr fun r : Row j => fixed hν hS ha h hμ hb hd he r hη
  filter_upwards [hj,hf] with n hn hf P Q hP hPC hQ f g hfm hgm hfd hgd hf' hg'
  let F := field S z (a n)
  have hF : Measurable F := (lattice_scaled hS z (a n)).1
  let T := ν.toMeasure[g | information (location (a n) ⁻¹' D)]
  let m := Cell.mean ν b j F g
  let V (σ : Ω) := m (read b j (F σ))
  have hm (r) : m r ∈ Set.Icc (0:ℝ) 1 := Cell.mean_mem ν b j F hg' r
  have hVm : Measurable V := (measurable_of_finite m).comp ((Cell.measurable_read b j).comp hF)
  have hle := Cell.information_le (location (a n) ⁻¹' D)
  have hTm : Measurable T := stronglyMeasurable_condExp.measurable.mono hle le_rfl
  have hg₂ : MemLp g 2 ν.toMeasure := unit_memLp hgm hg'
  have hT₂ : MemLp T 2 ν.toMeasure := hg₂.condExp one_le_two
  have hV₂ : MemLp V 2 ν.toMeasure := unit_memLp hVm fun σ => hm _
  have hTV : (∫ σ, |T σ - V σ| ∂ν.toMeasure) ≤ δ/4 := by
    refine (mean_le_root (hT₂.sub hV₂)).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨by positivity,(hn g hgm hg' (hgd.mono hQ)).le⟩
  have hTi : Integrable T ν.toMeasure := integrable_condExp
  have hVi : Integrable V ν.toMeasure := hV₂.integrable one_le_two
  have hfb : ∀ᵐ σ ∂ν.toMeasure, ‖f σ‖ ≤ 1 := .of_forall fun σ =>
    (Real.norm_of_nonneg (hf' σ).1).trans_le (hf' σ).2
  have hfm' : Measurable[information (location (a n) ⁻¹' D)] f :=
    Cell.measurable_local hfm (hfd.mono hP)
  have e₁ : (∫ σ, f σ * g σ ∂ν.toMeasure) = ∫ σ, T σ * f σ ∂ν.toMeasure := by
    simp_rw [mul_comm (f _)]
    exact project_pair hle (Test.of_mem hgm hg') (Test.of_mem hfm hf') hfm'
  have e₂ : (∫ σ, g σ ∂ν.toMeasure) = ∫ σ, T σ ∂ν.toMeasure := (integral_condExp hle).symm
  have i₁ : Integrable (fun σ => T σ * f σ) ν.toMeasure :=
    hTi.mul_bdd hfm.aestronglyMeasurable hfb
  have i₂ : Integrable (fun σ => V σ * f σ) ν.toMeasure :=
    hVi.mul_bdd hfm.aestronglyMeasurable hfb
  have b₁ : |(∫ σ, f σ * g σ ∂ν.toMeasure) - ∫ σ, V σ * f σ ∂ν.toMeasure| ≤ δ/4 := by
    rw [e₁,← integral_sub i₁ i₂,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hTi.sub hVi).abs (.of_forall fun σ => ?_)).trans hTV
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf' σ).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf' σ).2
  have b₂ : |(∫ σ, V σ ∂ν.toMeasure) - ∫ σ, g σ ∂ν.toMeasure| ≤ δ/4 := by
    rw [e₂,abs_sub_comm,← integral_sub hTi hVi]
    exact abs_integral_le_integral_abs.trans hTV
  have hVs (σ) : V σ = ∑ r, m r * X r (F σ) := by
    simp only [V,X,flag,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hXF (r) : Measurable fun σ => X r (F σ) := (hX r).comp hF
  have hXi (r) : Integrable (fun σ => X r (F σ)) ν.toMeasure :=
    (unit_memLp (hXF r) fun σ => hX' r _).integrable one_le_two
  have hXf (r) : Integrable (fun σ => f σ * X r (F σ)) ν.toMeasure := by
    simp_rw [mul_comm (f _)]
    exact (hXi r).mul_bdd hfm.aestronglyMeasurable hfb
  have s₁ : (∫ σ, V σ * f σ ∂ν.toMeasure) = ∑ r, m r * ∫ σ, f σ * X r (F σ) ∂ν.toMeasure := by
    simp_rw [hVs,Finset.sum_mul,mul_assoc,mul_comm _ (f _)]
    rw [integral_finsetSum _ fun r _ => (hXf r).const_mul _]
    simp_rw [integral_const_mul]
  have s₂ : (∫ σ, V σ ∂ν.toMeasure) = ∑ r, m r * ∫ σ, X r (F σ) ∂ν.toMeasure := by
    simp_rw [hVs]
    rw [integral_finsetSum _ fun r _ => (hXi r).const_mul _]
    simp_rw [integral_const_mul]
  let c := ∫ σ, f σ ∂ν.toMeasure
  have hc : |c| ≤ 1 := by
    have h₀ : 0 ≤ c := integral_nonneg fun σ => (hf' σ).1
    rw [abs_of_nonneg h₀]
    have := integral_mono (μ := ν.toMeasure) ((unit_memLp hfm hf').integrable one_le_two)
      (integrable_const (1:ℝ)) fun σ => (hf' σ).2
    simpa using this
  have b₃ : |(∫ σ, V σ * f σ ∂ν.toMeasure) - c * ∫ σ, V σ ∂ν.toMeasure| ≤ δ/4 := by
    have hs : (∫ σ, V σ * f σ ∂ν.toMeasure) - c * (∫ σ, V σ ∂ν.toMeasure) =
        ∑ r, m r * ((∫ σ, f σ * X r (F σ) ∂ν.toMeasure) - c * ∫ σ, X r (F σ) ∂ν.toMeasure) := by
      rw [s₁,s₂,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hs]
    have ht (r : Row j) : |m r * ((∫ σ, f σ * X r (F σ) ∂ν.toMeasure) -
        c * ∫ σ, X r (F σ) ∂ν.toMeasure)| ≤ 2*η := by
      have h₁ := hf r f hfm hf' (hfd.mono hPC)
      have h₂ : Real.sqrt (∫ ω, ((μ.toMeasure[X r | info (⋃ i, C i)]) ω -
          ∫ η, X r η ∂μ.toMeasure)^2 ∂μ.toMeasure) ≤ η :=
        Real.sqrt_le_iff.mpr ⟨hη.le,(deviation_mono hC (unit_memLp (hX r) (hX' r)) _).trans (hw r).le⟩
      rw [abs_mul,abs_of_nonneg (hm r).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hm r).2).trans
        (h₁.trans ((add_le_add_left h₂ η).trans_eq (two_mul η).symm))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ => ht r).trans ?_)
    rw [Finset.card_univ,nsmul_eq_mul]
    change N * (2*(δ/(8*(N+1)))) ≤ δ/4
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hδ]
  have b₄ : |c * (∫ σ, V σ ∂ν.toMeasure) - c * ∫ σ, g σ ∂ν.toMeasure| ≤ δ/4 := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans b₂
  have t₁ := abs_sub_le (∫ σ, f σ * g σ ∂ν.toMeasure) (∫ σ, V σ * f σ ∂ν.toMeasure)
    (c * ∫ σ, g σ ∂ν.toMeasure)
  have t₂ := abs_sub_le (∫ σ, V σ * f σ ∂ν.toMeasure) (c * ∫ σ, V σ ∂ν.toMeasure)
    (c * ∫ σ, g σ ∂ν.toMeasure)
  change |(∫ σ, f σ * g σ ∂ν.toMeasure) - c * ∫ σ, g σ ∂ν.toMeasure| ≤ δ
  linarith only [t₁,t₂,b₁,b₃,b₄,hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint
