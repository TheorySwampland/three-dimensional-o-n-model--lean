module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Conserve
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Conservation against exterior tests with a single cost bound on the compact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Construction.Response (integrable_weight)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

/-- The stress is conserved beside an input. -/
theorem View.conserved (S : View hν F p s T W κ M δ R₀ Λ) (μ : Fin n → Mark) {x : Config 2 n} (a : Fin 3)
    {φ : Point 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ y ∈ tsupport φ, Free₀ R₀ (Fin.cons y x : Config 2 (n+1))) :
    ∑ i, ∫ y, fderiv ℝ φ y (axis i) * mean Λ Δ W (Fin.cons (.inr (i,a)) μ) (Fin.cons y x) = 0 := by
  classical
  obtain ⟨hκ,hκ₁,hM,hδ⟩ := S.templates.size
  -- a margin around the support
  have hcons : Continuous fun y : Point 2 => (Fin.cons y x : Config 2 (n+1)) :=
    continuous_pi fun i => by
      cases i using Fin.cases with
      | zero => exact continuous_id
      | succ i => exact continuous_const
  have hopen : IsOpen {y : Point 2 | Free₀ R₀ (Fin.cons y x : Config 2 (n+1))} := (free_open R₀ (n+1)).preimage hcons
  obtain ⟨r₀,hr₀,hr₀'⟩ := hc.isCompact.exists_cthickening_subset_open hopen hs
  let L := cthickening r₀ (tsupport φ)
  have hL : IsCompact L := hc.isCompact.cthickening
  have hLf : ∀ y ∈ L, Free₀ R₀ (Fin.cons y x : Config 2 (n+1)) := fun y hy => hr₀' hy
  obtain ⟨ρ,hρ,hap⟩ := apart_compact (hL.image hcons) (by rintro _ ⟨y,hy,rfl⟩; exact hLf y hy)
  obtain ⟨K,_,hbound⟩ := S.observer.moving x ρ hL
  have hap' (y : Point 2) (hy : y ∈ L) := hap _ ⟨y,hy,rfl⟩
  have hsub : tsupport φ ⊆ L := self_subset_cthickening _
  let E (e : ℝ) (i : Fin 3) (y : Point 2) : ℝ :=
    Λ (array Δ W (Fin.cons e fun _ => e) (Fin.cons (.inr (i,a)) μ) (Fin.cons y x))
  let G (e : ℝ) : Table := array Δ W (fun _ => e) μ x
  have hE (e : ℝ) (i : Fin 3) (y : Point 2) : E e i y = Λ (place y (scaled Δ e (W i a)) * G e) :=
    congrArg Λ (array_cons e (fun _ => e) (.inr (i,a)) μ y x)
  have hEc (e : ℝ) (he : 0 < e ∧ 2*e < ρ) (i : Fin 3) (y : Point 2) (hy : y ∈ L) : ContinuousAt (E e i) y :=
    S.head_continuousAt hρ (hap' y hy).1 (hap' y hy).2 he fun _ => he
  -- the divergence of the tables
  let D (e : ℝ) : Table := (κ*e)⁻¹ • ∑ i, (slide i (κ*e) (scaled Δ e (W i a)) - scaled Δ e (W i a))
  let J (e : ℝ) : ℝ := ∫ y, φ y * Λ (place y (D e) * G e)
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, (0 < e ∧ 2*e < ρ) ∧ (κ*e < ρ/2 ∧ 2*e < ρ/2) ∧ κ*e < r₀ := by
    have hpos : 0 < min (ρ/4) (r₀/2) := lt_min (by positivity) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hpos] with e he
    have h₁ : e < ρ/4 := he.2.trans_le (min_le_left _ _)
    have h₂ : e < r₀/2 := he.2.trans_le (min_le_right _ _)
    have h₃ : κ*e ≤ e := mul_le_of_le_one_left he.1.le hκ₁
    refine ⟨⟨he.1,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith only [h₁,h₂,h₃,hρ,hr₀,he.1]
  have hJ : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨A,hA,hseed⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
    let C := (∫ y, |φ y|) * (K^(n+2) * (M/ρ^(4+δ) * A^n))
    have hlim : Tendsto (fun e : ℝ => C*e^δ) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul C
      rwa [Real.zero_rpow hδ.ne',mul_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hsmall] with e he
    have hpt (y : Point 2) (hy : y ∈ L) : |Λ (place y (D e) * G e)| ≤ K^(n+2) * (M/ρ^(4+δ) * A^n) * e^δ := by
      have hDc : D e ∈ Clean (ball 0 ρ) := by
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ ?_
          (scaled_ball S.templates i a he.1.1 he.1.2))
        refine clean_mono ?_ (clean_place ((κ*e) • axis i) (scaled_ball S.templates i a (ρ := ρ/2) he.1.1 he.2.1.2))
        rintro _ ⟨z,hz,rfl⟩
        rw [mem_ball_zero_iff] at hz ⊢
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul,axis,Pi.norm_single,norm_one,mul_one,Real.norm_of_nonneg (mul_pos hκ he.1.1).le]
        linarith only [hz,he.2.1.1]
      have hb := hbound y hy
        (T := Fin.cons (D e) fun k => seed Δ W e (μ k)) (M := Fin.cons (M*e^δ/ρ^(4+δ)) fun _ => A)
        ⟨fun _ => hρ,fun i => by
          cases i using Fin.cases with
          | zero => exact hDc
          | succ i => exact (hseed e he.1.1 he.1.2 (μ i)).1,(hap' y hy).1,(hap' y hy).2⟩ fun i => by
          cases i using Fin.cases with
          | zero => exact S.templates.divergence a e he.1.1 ρ he.1.2
          | succ i => exact (hseed e he.1.1 he.1.2 (μ i)).2
      rw [Fin.prod_univ_succ,Fin.prod_univ_succ] at hb
      simp only [Fin.cons_zero,Fin.cons_succ,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hb
      refine hb.trans (le_of_eq ?_)
      ring
    have hint : Integrable (fun y => |φ y| * (K^(n+2) * (M/ρ^(4+δ) * A^n) * e^δ)) :=
      ((hφ.continuous.integrable_of_hasCompactSupport hc).abs).mul_const _
    refine (norm_integral_le_of_norm_le hint (.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs,abs_mul]
      by_cases hy : φ y = 0
      · rw [hy,abs_zero,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hpt y (hsub (subset_tsupport _ hy))) (abs_nonneg _)
    · rw [integral_mul_const]
      unfold C
      ring
  -- summation by parts
  have hparts : ∀ᶠ e : ℝ in 𝓝[>] 0, J e = ∑ i, ∫ y, quotient φ i (κ*e) y * E e i y := by
    filter_upwards [hsmall] with e he
    have hκe : 0 < κ*e := mul_pos hκ he.1.1
    have hnorm (i : Fin 3) : ‖(κ*e) • (axis i : Point 2)‖ = κ*e := by
      rw [norm_smul,axis,Pi.norm_single,norm_one,mul_one,Real.norm_of_nonneg hκe.le]
    have hmem (i : Fin 3) (y : Point 2) (hy : y ∈ tsupport φ) : y + (κ*e) • axis i ∈ L := by
      refine mem_cthickening_of_dist_le _ y _ _ hy ?_
      rw [dist_eq_norm,add_sub_cancel_left,hnorm]
      exact he.2.2.le
    have h₁ (i : Fin 3) : Integrable fun y => E e i y * φ y :=
      integrable_weight hφ.continuous hc fun y hy => hEc e he.1 i y (hsub hy)
    have h₂ (i : Fin 3) : Integrable fun y => E e i (y + (κ*e) • axis i) * φ y :=
      integrable_weight (F := fun y => E e i (y + (κ*e) • axis i)) hφ.continuous hc fun y hy =>
        (hEc e he.1 i _ (hmem i y hy)).comp (f := fun y => y + (κ*e) • axis i)
          (continuous_id.add continuous_const).continuousAt
    have h₃ (i : Fin 3) : (∫ y, E e i (y + (κ*e) • axis i) * φ y) = ∫ y, E e i y * φ (y - (κ*e) • axis i) := by
      have := integral_add_right_eq_self (μ := (volume : Measure (Point 2)))
        (fun y => E e i y * φ (y - (κ*e) • axis i)) ((κ*e) • axis i)
      simpa only [add_sub_cancel_right] using this
    have h₄ (i : Fin 3) : Integrable fun y => E e i y * φ (y - (κ*e) • axis i) := by
      have := (h₂ i).comp_sub_right ((κ*e) • axis i)
      simpa only [sub_add_cancel] using this
    have h₅ (y : Point 2) : φ y * Λ (place y (D e) * G e) =
        ∑ i, (κ*e)⁻¹ * (E e i (y + (κ*e) • axis i) * φ y - E e i y * φ y) := by
      have h₆ : place y (D e) * G e = (κ*e)⁻¹ • ∑ i, (place (y + (κ*e) • axis i) (scaled Δ e (W i a)) * G e -
          place y (scaled Δ e (W i a)) * G e) := by
        unfold D
        rw [map_smul,map_sum,smul_mul_assoc,Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sub,slide_place,place_place,sub_mul,add_comm y]
      rw [h₆,map_smul,map_sum,smul_eq_mul,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub,hE,hE]
      ring
    change ∫ y, φ y * Λ (place y (D e) * G e) = _
    simp only [h₅]
    refine (integral_finsetSum _ fun i _ => ((h₂ i).sub (h₁ i)).const_mul _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₆ : (∫ y, (E e i (y + (κ*e) • axis i) * φ y - E e i y * φ y)) =
        ∫ y, (E e i y * φ (y - (κ*e) • axis i) - E e i y * φ y) := by
      refine (integral_sub (h₂ i) (h₁ i)).trans ?_
      rw [h₃ i]
      exact (integral_sub (h₄ i) (h₁ i)).symm
    refine (integral_const_mul _ _).trans ((congrArg ((κ*e)⁻¹ * ·) h₆).trans ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change _ = (κ*e)⁻¹ * (φ (y - (κ*e) • axis i) - φ y) * E e i y
    ring
  -- the limit of each term
  have hterm (i : Fin 3) : Tendsto (fun e => ∫ y, quotient φ i (κ*e) y * E e i y) (𝓝[>] 0)
      (𝓝 (∫ y, -fderiv ℝ φ y (axis i) * mean Λ Δ W (Fin.cons (.inr (i,a)) μ) (Fin.cons y x))) := by
    let f (y : Point 2) : ℝ := mean Λ Δ W (Fin.cons (.inr (i,a)) μ) (Fin.cons y x)
    have hfc : ContinuousOn f L := fun y hy =>
      (ContinuousAt.comp (f := fun y => (Fin.cons y x : Config 2 (n+1))) (S.continuousAt _ (hLf y hy))
        hcons.continuousAt).continuousWithinAt
    obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn hfc
    obtain ⟨C,hC,hquot⟩ := quotient_bound hφ hc
    have hdiag : Tendsto (fun e : ℝ => (Fin.cons e fun _ => e : Fin (n+1) → ℝ)) (𝓝[>] 0) (fine (n+1)) := by
      refine fine_diagonal.congr fun e => ?_
      funext k
      cases k using Fin.cases <;> rfl
    have hunif := hdiag.eventually (S.uniform (Fin.cons (.inr (i,a)) μ) (hL.image hcons)
      (by rintro _ ⟨y,hy,rfl⟩; exact hLf y hy) one_pos)
    have hκlim : Tendsto (fun e : ℝ => κ*e) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have := (tendsto_id.const_mul κ : Tendsto (fun e : ℝ => κ*e) (𝓝 0) _).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [mul_zero] at this
      · filter_upwards [self_mem_nhdsWithin] with e he using mul_pos hκ he
    have hout (e : ℝ) (he : 0 < κ*e ∧ κ*e < r₀) (y : Point 2) (hy : y ∉ L) : quotient φ i (κ*e) y = 0 := by
      have h₁ : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hsub h)
      have h₂ : φ (y - (κ*e) • axis i) = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (by
        refine mem_cthickening_of_dist_le _ _ _ _ h ?_
        rw [dist_eq_norm,sub_sub_cancel,norm_smul,axis,Pi.norm_single,norm_one,mul_one,Real.norm_of_nonneg he.1.le]
        exact he.2.le)
      rw [quotient,h₁,h₂,sub_zero,mul_zero]
    refine tendsto_integral_filter_of_dominated_convergence (L.indicator fun _ => C*(B+1)) ?_ ?_ ?_ ?_
    · filter_upwards [hsmall] with e he
      have hκe : 0 < κ*e := mul_pos hκ he.1.1
      have h₁ : Continuous fun y => quotient φ i (κ*e) y * E e i y := by
        refine continuous_iff_continuousAt.mpr fun y => ?_
        have hq : Continuous (quotient φ i (κ*e)) := by
          unfold quotient
          have := hφ.continuous
          fun_prop
        by_cases hy : y ∈ tsupport (quotient φ i (κ*e))
        · refine hq.continuousAt.mul (hEc e he.1 i y ?_)
          refine closure_minimal (fun z hz => ?_) hL.isClosed hy
          by_contra hn
          exact hz (hout e ⟨hκe,he.2.2⟩ z hn)
        · have h₂ := notMem_tsupport_iff_eventuallyEq.mp hy
          refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq (h₂.mono fun z hz => ?_)
          change quotient φ i (κ*e) z * _ = 0
          rw [hz,Pi.zero_apply,zero_mul]
      exact h₁.aestronglyMeasurable
    · filter_upwards [hsmall,hunif] with e he hu
      refine .of_forall fun y => ?_
      by_cases hy : y ∈ L
      · rw [Set.indicator_of_mem hy,Real.norm_eq_abs,abs_mul]
        have h₁ := hu _ ⟨y,hy,rfl⟩
        have h₂ := hB y hy
        rw [Real.norm_eq_abs] at h₂
        have h₃ : |E e i y| ≤ B + 1 := by
          have h₄ := abs_sub_abs_le_abs_sub (E e i y) (f y)
          have h₅ : |E e i y - f y| ≤ 1 := h₁
          linarith only [h₂,h₄,h₅]
        exact mul_le_mul (hquot i _ (mul_pos hκ he.1.1) y) h₃ (abs_nonneg _) hC
      · rw [Set.indicator_of_notMem hy,hout e ⟨mul_pos hκ he.1.1,he.2.2⟩ y hy,zero_mul,norm_zero]
    · exact (integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.measurableSet
    · refine .of_forall fun y => ?_
      have h₁ := (quotient_limit hφ i y).comp hκlim
      by_cases hy : y ∈ L
      · exact h₁.mul ((S.limit _ (hLf y hy)).comp hdiag)
      · have h₂ : fderiv ℝ φ y = 0 := fderiv_of_notMem_tsupport ℝ fun h => hy (hsub h)
        have h₃ : -fderiv ℝ φ y (axis i) * f y = 0 := by rw [h₂]; simp
        refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_ |>.trans (le_of_eq (congrArg 𝓝 h₃.symm))
        filter_upwards [hsmall] with e he
        rw [hout e ⟨mul_pos hκ he.1.1,he.2.2⟩ y hy,zero_mul]
  have h₁ := (hJ.congr' hparts)
  have h₂ := tendsto_finsetSum Finset.univ fun i _ => hterm i
  have h₃ := tendsto_nhds_unique h₁ h₂
  simp only [neg_mul,integral_neg,Finset.sum_neg_distrib] at h₃
  linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
