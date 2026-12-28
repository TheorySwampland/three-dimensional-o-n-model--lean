module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.EstimateState
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Word

/-! Wick control uses only separated contractions. Each heat
orbit is bounded already on one magnetic realization, without a
contact covariance or an identification across different laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation
open NonGaussian.Pairing
open Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Collision (powerKernel)
open Crossing (Spectrum)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ}
    {n : ℕ} {r : ℝ} {x : Config 2 n} (d : Bond.Radial Q Δ μ)

theorem wick (hw : WordBound Q) (l : Fin n → Fin 2) (hx : Function.Injective x) :
    d.K n l x ≤ pairSum (sameColor l (fun i j => powerKernel Δ (x i) (x j))) Finset.univ := by
  have hk := (Crossing.word_wick d.moments d.separated
    (Crossing.rescale_bound hw d.unit.property.le) l x hx).2
  refine hk.trans_eq ?_
  let C := sameColor l (fun i j => d.K 2 ![0,0] ![x i,x j])
  let D := sameColor l (fun i j => powerKernel Δ (x i) (x j))
  have he (i j : Fin n) (hij : i ≠ j) : C i j = D i j := by
    simp only [C,D,sameColor]
    rw [Crossing.pair_of_axis d.conformal d.axis (hx.ne hij)]
  exact tendsto_nhds_unique tendsto_const_nhds
    (Crossing.contractions (C := fun _ => C) (D := D)
      (fun i j hij => tendsto_const_nhds.congr fun _ => (he i j hij).symm) Finset.univ)

open Stress.Insertion.Wick

theorem majorize (hw : WordBound Q) (hr : 0 < r) (p : Point 2) (l : Fin n → Fin 2)
    (hx : Function.Injective x) (hd : ∀ i, 2 ≤ r * radius (x i - p)) :
    ((r ^ Δ) ^ n) ^ 2 * majorant (magneticExtension d.K) Δ l (magnify r (p,x)) ≤
      (count n * orderedWeight Δ p x) ^ 2 := by
  let v := magnify r (p,x)
  let L := Fin.append l l
  let C := sameColor L fun i j => powerKernel Δ (doubled v i) (doubled v j)
  let a := factors Δ r v
  let y := doubledWeight Δ p x
  have he := external_distinct (magnify_injective hr (p := (p,x)) hx) (exterior hr hd)
  have hk : spin (magneticExtension d.K) (n+n) L (doubled v) ≤ pairSum C Finset.univ :=
    (congrFun (magneticExtension_spin d.K (n+n) L) _).trans_le (wick d hw L he)
  have hC : ∀ i j, 0 ≤ C i j := by
    intro i j
    unfold C sameColor powerKernel
    split
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    · exact le_rfl
  have ha : ∀ i, 0 ≤ a i := factors_nonneg Δ hr v
  have hy : ∀ i, 0 ≤ y i := doubledWeight_nonneg Δ p x
  have edge (i j) (hij : i < j) : a i * a j * C i j ≤ y i * y j := by
    unfold C sameColor
    split
    · exact doubled_edge ((by norm_num : (0:ℝ) < 1/2).trans d.lower) hr hd i j hij
    · rw [mul_zero]
      exact mul_nonneg (hy i) (hy j)
  calc
    _ = (∏ i, factors Δ r v i) * spin (magneticExtension d.K) (n+n) L (doubled v) := by
      rw [product_factors,mul_assoc]
      rfl
    _ ≤ (∏ i, a i) * pairSum C Finset.univ :=
      mul_le_mul_of_nonneg_left hk (Finset.prod_nonneg fun i _ => ha i)
    _ ≤ _ := (weighted_pairs hC ha hy edge Finset.univ).trans_eq (product_weight Δ p x)

theorem small (hw : WordBound Q) (hc : (magneticExtension d.K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hx : Good x) (hr : 0 < r) (hu : r ≤ 1/2) :
    ‖scaled (magneticExtension d.K) Δ l x r‖ ≤
      |count n * orderedWeight Δ 0 (inversion ∘ x)| / size Δ x := by
  have hi := Stress.Insertion.Radial.inv_injective.comp hx.1
  have hd := state_exterior hx hr hu
  have he := majorize d hw (inv_pos.mpr hr) 0 l hi hd
  have hi' : Function.Injective (magnify r⁻¹ (0,inversion ∘ x)) :=
    magnify_injective (inv_pos.mpr hr) hi
  rw [majorant_state hc l hi' (exterior (inv_pos.mpr hr) hd), invert_magnify hr,
    size_scale Δ hr] at he
  rw [le_div_iff₀ (size_pos Δ hx)]
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  rw [sq_abs]
  refine le_trans (le_of_eq ?_) he
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (energy_pos Δ n hr)]
  have hv : (r⁻¹ ^ Δ)^n = (energy Δ n r)⁻¹ := by
    rw [energy,Real.inv_rpow hr.le,inv_pow]
  rw [hv]
  have hn := (energy_pos Δ n hr).ne'
  field_simp

theorem bounded (hw : WordBound Q) (hc : (magneticExtension d.K).IsConformal (fun _ => Δ)) :
    BoundedOrbit (magneticExtension d.K) Δ := by
  intro m l y hy
  have hs : ContinuousOn (scaled (magneticExtension d.K) Δ l y) (Set.Icc (1/2) 1) :=
    fun _ ht => (scaled_continuous hc l hy ((by norm_num : (0:ℝ) < 1/2).trans_le
      ht.1) ht.2).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  refine ⟨max C (|count m * orderedWeight Δ 0 (inversion ∘ y)| / size Δ y),fun t ht ht' => ?_⟩
  rcases le_total t (1/2) with hu|hu
  · exact (small d hw hc l hy ht hu).trans (le_max_right ..)
  exact (hC t ⟨hu,ht'⟩).trans (le_max_left ..)

theorem orbit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) :
    BoundedOrbit (magneticExtension d.K) Δ :=
  bounded d (Bond.cluster_wick hν hS hf h.cluster) (conformal d hν hS hf h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere
end
