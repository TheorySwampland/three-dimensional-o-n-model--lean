module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite tables for all entries of the stress tensor, at every scale. Their
prices at a wall, the price of the difference of two scales, of a small shift
and of the divergence are uniform over all lattices near the cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary Eigen UnitRadius)
open Planar.Stress.Visible.Spin (Family)
open Equator.Rigid (Measured normalizedKernel)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ}

/-- Tables of all scales for a tensor of energy three. The number `κ` is the
relative size of the shifts. -/
structure Templates (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest) (s : System Q Δ)
    (T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)) (W : Fin 3 → Fin 3 → Table)
    (κ M δ : ℝ) : Prop where
  size : 0 < κ ∧ κ ≤ 1 ∧ 0 < M ∧ 0 < δ
  clean : ∀ i j, W i j ∈ Clean (Inner 0 (unit/64))
  low : ∀ i j, cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ (W i j)) = (T i j).val
  price : ∀ i j (e : ℝ), 0 < e → ∀ L, 2*e < L → Priced hν F p Q (scaled Δ e (W i j)) L (M/L^(3:ℝ))
  compare : ∀ i j (e e' : ℝ), 0 < e' → e' ≤ e → ∀ L, 2*e < L →
    Priced hν F p Q (scaled Δ e (W i j) - scaled Δ e' (W i j)) L (M*e^δ/L^(3+δ))
  slope : ∀ i j k (e : ℝ), 0 < e → ∀ t ∈ Set.Icc 0 κ, ∀ L, 2*e < L →
    Priced hν F p Q (slide k (t*e) (scaled Δ e (W i j)) - scaled Δ e (W i j)) L (M*e/L^(4:ℝ))
  divergence : ∀ j (e : ℝ), 0 < e → ∀ L, 2*e < L →
    Priced hν F p Q ((κ*e)⁻¹ • ∑ i, (slide i (κ*e) (scaled Δ e (W i j)) - scaled Δ e (W i j))) L
      (M*e^δ/L^(4+δ))

theorem cut_scaled (s : System Q Δ) {v : space Q Δ}
    (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v) {W : Table}
    (hW : W ∈ Clean (Inner 0 1))
    (hx : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ W) = v) {l : ℝ}
    (hl : UnitRadius l) :
    cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ (scaled Δ l W)) = v := by
  rw [scaled,map_smul,map_smul,state_stretch s.geometry.conformal s.geometry.bounded hl hW,
    cut_flow s.geometry.conformal s.geometry.bounded hl,hx,hv l hl,
    inv_smul_smul₀ (Real.rpow_pos_of_pos hl.1 _).ne']

private theorem rate {e L δ δ' a : ℝ} (he : 0 < e) (hL : 2*e < L) (h : δ ≤ δ') :
    e^δ'/L^(a+δ') ≤ e^δ/L^(a+δ) := by
  have hL₀ : 0 < L := by linarith only [he,hL]
  have h₁ (d : ℝ) : e^d/L^(a+d) = (e/L)^d/L^a := by
    rw [Real.rpow_add hL₀,Real.div_rpow he.le hL₀.le,div_div,mul_comm (L^a)]
  rw [h₁,h₁]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (div_pos he hL₀)
    ((div_le_one hL₀).mpr (by linarith only [he,hL])) h) (Real.rpow_nonneg hL₀.le _)

/-- Every stress tensor has templates. -/
theorem exists_templates_of_scales (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) (hs : Critical.Interaction.Scales Q Δ) (s : System Q Δ)
    {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    (hT : Stress s T) :
    ∃ W κ M δ, Templates hν F p s T W κ M δ := by
  have hf := (Equator.Orbit.fixed_iff_scales hν hS hp hQ).mpr ⟨Δ,hs⟩
  have hu := unit_pos
  choose W₀ hW₀ hx₀ using fun i j => exists_table s (T i j).property.1
  let W (i j : Fin 3) : Table := scaled Δ (1/64) (W₀ i j)
  have hsmall : unit ≤ 1 := by unfold unit; norm_num
  have hW (i j : Fin 3) : W i j ∈ Clean (Inner 0 (unit/64)) := by
    have h := clean_scaled (Δ := Δ) (by norm_num : (0:ℝ) < 1/64) (hW₀ i j)
    rwa [show 1/64*unit = unit/64 by ring] at h
  have hx (i j : Fin 3) : cut s.geometry.conformal s.geometry.bounded 3
      (Table.state (normalizedKernel Q) Δ (W i j)) = (T i j).val :=
    cut_scaled s (T i j).property.1 (clean_mono (inner_mono hsmall) (hW₀ i j)) (hx₀ i j)
      ⟨by norm_num,by norm_num⟩
  have hW₁ (i j : Fin 3) : W i j ∈ Clean (Inner 0 unit) :=
    clean_mono (inner_mono (by linarith only [hu])) (hW i j)
  -- one finite set of points
  choose V hV hVs hVf using fun i j => exists_free (hW i j)
  let U := ⋃ i, ⋃ j, V i j
  have hWU (i j : Fin 3) : W i j ∈ Clean U :=
    clean_mono (Set.subset_iUnion_of_subset i (Set.subset_iUnion_of_subset j Set.Subset.rfl)) (hV i j)
  have hfree : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ k, Free κ (unit/64) k U := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => hVf i j] with κ hκ k x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    exact hκ i j k x hj
  obtain ⟨κ,hκ,hκ'⟩ := (hfree.and (Ioo_mem_nhdsGT (show 0 < unit/4 by linarith only [hu]))).exists
  choose M₁ δ₁ hM₁ hδ₁ h₁ h₂ using fun i j => scaled_price_of_fixed hν hS hp hf hQ hs s (T i j).property.1 (hW₁ i j) (hx i j)
  choose M₂ hM₂ h₃ using fun i j => slope_price_of_fixed hν hS hp hf hQ hs s (T i j).property.1 (hW i j) (hWU i j)
    hκ'.2.le hκ (hx i j)
  obtain ⟨δ₂,hδ₂,h₄⟩ := divergence_price_of_fixed hν hS hp hf hQ hs s
  choose M₃ hM₃ h₅ using fun j => h₄ hT.covariant j (fun i => hW i j) (fun i => hWU i j) hκ'.1 hκ'.2.le hκ
    (fun i => hx i j)
  let N := (∑ i, ∑ j, M₁ i j) + (∑ i, ∑ j, M₂ i j) + (∑ j, M₃ j) + 1
  have hs₁ : 0 ≤ ∑ i, ∑ j, M₁ i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hM₁ i j).le
  have hs₂ : 0 ≤ ∑ i, ∑ j, M₂ i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM₂ i j
  have hs₃ : 0 ≤ ∑ j, M₃ j := Finset.sum_nonneg fun j _ => hM₃ j
  have hN₁ (i j : Fin 3) : M₁ i j ≤ N := by
    have h₆ := Finset.single_le_sum (f := fun j => M₁ i j) (fun j _ => (hM₁ i j).le) (Finset.mem_univ j)
    have h₇ := Finset.single_le_sum (f := fun i => ∑ j, M₁ i j)
      (fun i _ => Finset.sum_nonneg fun j _ => (hM₁ i j).le) (Finset.mem_univ i)
    unfold N
    linarith only [h₆,h₇,hs₂,hs₃]
  have hN₂ (i j : Fin 3) : M₂ i j ≤ N := by
    have h₆ := Finset.single_le_sum (f := fun j => M₂ i j) (fun j _ => hM₂ i j) (Finset.mem_univ j)
    have h₇ := Finset.single_le_sum (f := fun i => ∑ j, M₂ i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hM₂ i j) (Finset.mem_univ i)
    unfold N
    linarith only [h₆,h₇,hs₁,hs₃]
  have hN₃ (j : Fin 3) : M₃ j ≤ N := by
    have h₆ := Finset.single_le_sum (f := M₃) (fun j _ => hM₃ j) (Finset.mem_univ j)
    unfold N
    linarith only [h₆,hs₁,hs₂]
  have hN : 0 < N := by unfold N; linarith only [hs₁,hs₂,hs₃]
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₂ ∧ ∀ i j, δ ≤ δ₁ i j := by
    have h₆ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, δ ≤ δ₁ i j := eventually_all.mpr fun i => eventually_all.mpr fun j => by
      filter_upwards [Ioo_mem_nhdsGT (hδ₁ i j)] with δ h using h.2.le
    obtain ⟨δ,h₇,h₈,h₉⟩ := (h₆.and (Ioo_mem_nhdsGT hδ₂)).exists
    exact ⟨δ,h₈,h₉.le,h₇⟩
  refine ⟨W,κ,N,δ,⟨hκ'.1,by linarith only [hκ'.2,hsmall],hN,hδ⟩,hW,hx,fun i j e he L hL => ?_,
    fun i j e e' he' he L hL => ?_,fun i j k e he t ht L hL => ?_,fun j e he L hL => ?_⟩
  · exact (h₁ i j e he L hL).mono (div_le_div_of_nonneg_right (hN₁ i j)
      (Real.rpow_nonneg (by linarith only [he,hL]) _))
  · refine (h₂ i j e e' he' he L hL).mono ?_
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul (hN₁ i j) (rate (he'.trans_le he) hL (hδ'.2 i j))
      (div_nonneg (Real.rpow_nonneg (he'.le.trans he) _) (Real.rpow_nonneg (by linarith only [he',he,hL]) _)) hN.le
  · exact (h₃ i j k e he t ht L hL).mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hN₂ i j) he.le)
      (Real.rpow_nonneg (by linarith only [he,hL]) _))
  · refine (h₅ j e he L hL).mono ?_
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul (hN₃ j) (rate he hL hδ'.1)
      (div_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg (by linarith only [he,hL]) _)) hN.le

theorem exists_templates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p)
    {T : Family (Primary (magneticExtension (normalizedKernel Q)) (Equator.Law.dimension p Q) 3)}
    (hT : Stress (of_measured hν hS hp hw hQ) T) :
    ∃ W κ M δ, Templates hν F p (of_measured hν hS hp hw hQ) T W κ M δ :=
  exists_templates_of_scales hν hS hp hQ (hw.primary hν hS hp hQ).2.1 (of_measured hν hS hp hw hQ) hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
