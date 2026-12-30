module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Thin.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Thin.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Thin.Decouple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Rectangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The field on a shrinking neighbourhood of a segment predicts
no fixed event. Choose finitely many magnetic events before the
neighbourhood, then compare with the spin prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Faint

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Recovery Recovery.Block
open Recovery.Cell (Row read)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Recovery.Strong.Mesh (field)
open Recovery.Block.Unit (Rectangular)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard (Flat)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint (middle separated middle_mem core)
open Recovery.Block.Joint (Test unit_memLp project_pair)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard (Weak)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint (flag flag_mem flag_measurable mean_le_root deviation_mono)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {u : ℕ → Length.Band} {S : LatticeFamily}
    {z a : ℕ → Spacing} {μ : FieldLaw 2} {D E : Set (Point 2)}

theorem remote (hS : IsRawField S) (h : Reheat.Realization S u a z μ) (hD : Rectangular D)
    (hE : Disjoint (closure D) (closure E)) (p q : Point 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℝ, 0 < w ∧ ∀ (I : Type) [Fintype I] (C : I → Set (Point 2)),
      (∀ i, Rectangular (C i)) →
      (Pairwise fun i k => Disjoint (closure (C i)) (closure (C k))) →
      (⋃ i, C i) ⊆ Metric.thickening w (segment ℝ p q) →
      ∀ᶠ n in atTop, ∀ P Q : Finset Site, (P : Set Site) ⊆ location (a n) ⁻¹' D →
        (P : Set Site) ⊆ location (a n) ⁻¹' ⋃ i, C i → (Q : Set Site) ⊆ location (a n) ⁻¹' E →
          Weak (XY.freeState (u n)) P Q δ := by
  classical
  obtain ⟨b,hb⟩ := Block.generates D μ
  have hone := Opening.Block.Distance.separated hS h hD hb hE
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
    eventually_all.mpr fun r => (germ hS h p q (X r) (hX r) (hX' r)).eventually_lt_const
      (pow_pos hη 2)
  obtain ⟨w,hw,hw₀⟩ := (hw.and self_mem_nhdsWithin).exists
  refine ⟨w,hw₀,fun I _ C hd he hC => ?_⟩
  have hf := eventually_all.mpr fun r : Row j => fixed hS h hb hd he r hη
  filter_upwards [hj,hf] with n hn hf P Q hP hPC hQ f g hfm hgm hfd hgd hf' hg'
  let ν := XY.freeState (u n)
  let F := field S (fun _ => z n) (a n)
  have hF : Measurable F := (lattice_scaled hS (fun _ => z n) (a n)).1
  let T := ν.toMeasure[g | Cell.information (location (a n) ⁻¹' D)]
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
  have hfm' : Measurable[Cell.information (location (a n) ⁻¹' D)] f :=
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

variable {p q : Point 2}

theorem single (hc : Corner) (hS : IsRawField S) (h : Reheat.Realization S u a z μ) (hpq : p ≠ q)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (har : ∀ n, (a n).val = (r n)⁻¹)
    {o : Point 2} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hE : Disjoint (closure (Metric.ball o R₀)) (closure E))
    {P Q : ℕ → Finset Site} (hP : ∀ n, Flat (P n))
    (hPD : ∀ n, (P n : Set Site) ⊆ location (a n) ⁻¹' Metric.ball o R₀)
    (hPn : ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop, ∀ x ∈ P n,
      ∃ c ∈ segment ℝ p q, dist (location (a n) x) c ≤ τ)
    (hQ : ∀ n, (Q n : Set Site) ⊆ location (a n) ⁻¹' E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, information (u n) ∅ (P n) (Q n) ≤ ε := by
  have hD : Rectangular (Metric.ball o R₀) := Separation.Transfer.rectangular o hR₀
  obtain ⟨d,hd,hgap⟩ := hD.separated hE
  let K := ‖o‖ + R₀
  obtain ⟨δ,hδ,hdec⟩ := decouples K d (ε/2) hd (half_pos hε)
  obtain ⟨w,hw,hrem⟩ := remote hS h hD hE p q hδ
  obtain ⟨N,hN⟩ := exists_nat_gt (‖q - p‖/w)
  have hN' : (0:ℝ) < N := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hw.le) hN
  have hN₀ : 0 < N := by exact_mod_cast hN'
  obtain ⟨R,τ,hR,hR',hτ,hgaps⟩ := gaps hc hpq hN₀ hd (half_pos hε)
  have hRw : R < w := by
    refine hR'.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hw).mp hN
    have h₀ : 0 < (N:ℝ)*w := by positivity
    linarith only [this,h₀]
  let C (i : Fin N) := Metric.ball (middle p q N i.val) R
  have hweak := hrem (Fin N) C (fun i => Separation.Transfer.rectangular _ hR)
    (fun i k hik => separated hN₀ hR' fun he => hik (Fin.ext he))
    (Set.iUnion_subset fun i x hx => Metric.mem_thickening_iff.mpr
      ⟨_,middle_mem i.isLt,(Metric.mem_ball.mp hx).trans hRw⟩)
  have hm : Tendsto (fun n => r n * Thermal.m (u n)) atTop (𝓝 0) :=
    h.mass.congr fun n => by rw [har,inv_inv]
  filter_upwards [hweak,hr.eventually hdec,hgaps.along hr hm,hPn τ hτ,
    hr.eventually_gt_atTop 0] with n hn₁ hn₂ hn₃ hn₄ h₀
  have hsub : core p q N R (a n) (P n) ⊆ P n := Finset.filter_subset _ _
  have hdist : ∀ x ∈ P n, ∀ y ∈ Q n, d*r n ≤ ‖x - y‖ := fun x hx y hy => by
    have h₁ := hgap _ (hPD n hx) _ (hQ n hy)
    rw [Recovery.Block.Unit.distance,har,inv_mul_eq_div] at h₁
    exact (le_div_iff₀ h₀).mp h₁
  have hnorm : ∀ x ∈ P n, ‖x‖ ≤ K*r n := fun x hx => by
    have h₁ := Metric.mem_ball.mp (hPD n hx)
    have h₂ : location (a n) 0 = 0 := by funext i; simp [location]
    have h₃ := Recovery.Block.Unit.distance (a n) x 0
    rw [h₂,sub_zero,dist_zero_right,har,inv_mul_eq_div] at h₃
    have h₄ := norm_le_norm_add_norm_sub' (location (a n) x) o
    rw [← dist_eq_norm] at h₄
    refine (div_le_iff₀ h₀).mp ?_
    rw [← h₃]
    unfold K
    linarith only [h₁,h₄]
  have hw₁ : Weak (XY.freeState (u n)) (core p q N R (a n) (P n)) (Q n) δ := by
    refine hn₁ _ _ (fun x hx => hPD n (hsub hx)) (fun x hx => ?_) (hQ n)
    obtain ⟨_,i,hi,hx⟩ := Finset.mem_filter.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  have h₁ := hn₂ (u n) _ _ (fun x hx => hnorm x (hsub hx)) (fun x hx => hdist x (hsub hx)) hw₁
  have h₂ := hn₃ (a n) (P n) (Q n) (har n) (hP n) hn₄ hdist
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Faint
