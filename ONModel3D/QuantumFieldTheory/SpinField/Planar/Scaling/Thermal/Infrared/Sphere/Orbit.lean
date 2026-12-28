module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.EstimateState
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Limit

/-! A separated power majorant suffices for bounded radial orbits.
In particular the component normalization on every scaled heated row
gives the magnetic radial geometry, with no common magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation
open NonGaussian.Pairing
open Stress.Geometry Stress.Insertion Stress.Insertion.Radial Stress.Insertion.Wick
open Collision (powerKernel)
open scoped Topology

variable {K : Kernel 2} {Δ r : ℝ} {n : ℕ} {x : Config 2 n}

theorem Separated.majorize (hw : Separated K Δ) (hΔ : 0 < Δ) (hr : 0 < r)
    (p : Point 2) (l : Fin n → Fin 2) (hx : Function.Injective x)
    (hd : ∀ i, 2 ≤ r * radius (x i - p)) :
    ((r ^ Δ) ^ n) ^ 2 * majorant (magneticExtension K) Δ l (magnify r (p,x)) ≤
      (count n * orderedWeight Δ p x) ^ 2 := by
  let v := magnify r (p,x)
  let L := Fin.append l l
  let C := sameColor L fun i j => powerKernel Δ (Stress.Insertion.Wick.doubled v i) (Stress.Insertion.Wick.doubled v j)
  let a := factors Δ r v
  let y := doubledWeight Δ p x
  have he := external_distinct (magnify_injective hr (p := (p,x)) hx) (exterior hr hd)
  have hk : spin (magneticExtension K) (n+n) L (Stress.Insertion.Wick.doubled v) ≤ pairSum C Finset.univ :=
    (congrFun (magneticExtension_spin K (n+n) L) _).trans_le (hw L he)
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
    · exact doubled_edge hΔ hr hd i j hij
    · rw [mul_zero]
      exact mul_nonneg (hy i) (hy j)
  calc
    _ = (∏ i, factors Δ r v i) * spin (magneticExtension K) (n+n) L (Stress.Insertion.Wick.doubled v) := by
      rw [product_factors,mul_assoc]
      rfl
    _ ≤ (∏ i, a i) * pairSum C Finset.univ :=
      mul_le_mul_of_nonneg_left hk (Finset.prod_nonneg fun i _ => ha i)
    _ ≤ _ := (weighted_pairs hC ha hy edge Finset.univ).trans_eq (product_weight Δ p x)

theorem Separated.small (hw : Separated K Δ) (hΔ : 0 < Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hx : Good x) (hr : 0 < r) (hu : r ≤ 1/2) :
    ‖scaled (magneticExtension K) Δ l x r‖ ≤
      |count n * orderedWeight Δ 0 (inversion ∘ x)| / size Δ x := by
  have hi := Stress.Insertion.Radial.inv_injective.comp hx.1
  have hd := state_exterior hx hr hu
  have he := hw.majorize hΔ (inv_pos.mpr hr) 0 l hi hd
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

theorem Separated.bounded (hw : Separated K Δ) (hΔ : 0 < Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ)) :
    BoundedOrbit (magneticExtension K) Δ := by
  intro m l y hy
  have hs : ContinuousOn (scaled (magneticExtension K) Δ l y) (Set.Icc (1/2) 1) :=
    fun _ ht => (scaled_continuous hc l hy ((by norm_num : (0:ℝ) < 1/2).trans_le
      ht.1) ht.2).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  refine ⟨max C (|count m * orderedWeight Δ 0 (inversion ∘ y)| / size Δ y),fun t ht ht' => ?_⟩
  rcases le_total t (1/2) with hu|hu
  · exact (hw.small hΔ hc l hy ht hu).trans (le_max_right ..)
  exact (hC t ⟨hu,ht'⟩).trans (le_max_left ..)

theorem geometry {S : LatticeFamily} {P : FieldLaw 2} (hS : IsRawField S)
    (hP : P ∈ Reheat.family S) (hs : Scales P Δ) (hΔ : 0 < Δ)
    (hc : Conformal (Reheat.componentKernel P) Δ) :
    Dose.Leg.Geometry (Reheat.componentKernel P) Δ := by
  obtain ⟨_,_,_,h⟩ := hP
  obtain ⟨_,_,_,hk,_,_,hu⟩ := h.canonical hS hs
  have he := conformal h hS hs hc
  exact ⟨he,Separated.bounded (separated h hS hs) hΔ he,
    fun m l _ hy => (hk m l).1.continuousOn.continuousAt
      ((Stress.Fixed.Construction.isOpen_injective_config _).mem_nhds hy),hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere
end
