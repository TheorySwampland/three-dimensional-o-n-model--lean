module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Seam.Atlas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Point.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Point.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Seam.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Cone.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Point.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Seam.Curves

/-! Point functions of growing order are rotation invariant up to a small error, uniformly in the rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation

section

variable {β : ℝ}

open Filter Set Metric
open scoped Topology

namespace Harmonic
open Stress.Fixed.Construction.Mesh.Rotation.Harmonic

open Grid (Law)
open NonGaussian (betaChi)

theorem growing_orders :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ C D : ℝ, 0 ≤ C → ∀ᶠ N : ℝ in atTop,
      ∀ (β : ℝ) (ν : Grid.Law) (R : ℝ) (m : ℕ) (U : ℕ → Family) (L : ℕ → ℝ → ℝ),
        Row β ν → (m : ℝ) ≤ 2 * N^α →
        DoubleConvex L N C → Comparison U L N C → Readings ν R N U →
        Shear.Curves ν R N m D → PlaneBound ν R N m := by
  obtain ⟨α, hα, hα', hd⟩ := degree_bound
  refine ⟨α, hα, hα', fun C D hC => ?_⟩
  filter_upwards [hd (5*C) (by positivity), of_angular D, eventually_ge_atTop 1]
    with N hn he hN β ν R m U L hν hm hl hc hr hq
  have hu := (Real.rpow_le_rpow_of_exponent_le hN hα'.le).trans_eq (Real.rpow_one _)
  refine he β ν R C m U L hν (hm.trans (mul_le_mul_of_nonneg_left hu zero_le_two)) hC
    hl hc hr hq ?_
  intro G hs hg d hd₀ hd'
  have hd₁ : 2 * (d : ℝ) ≤ m := by exact_mod_cast hd'.le
  exact hn G hs hg d hd₀ (by linarith only [hd₁, hm])

end Harmonic

end

section

variable {β : ℝ}

open Filter Set Metric
open scoped Topology

open QFTInfra.Foundation
open Real (exp)
open Grid (Law)
open Shear (Gap Good Regular gamma rotate slide)
open Harmonic (row seamCost period BoundedCharts Family coeff)

namespace Angular
open Stress.Fixed.Construction.Mesh.Rotation.Angular

variable {V : Signal} {L : ℕ → ℝ → ℝ} {ν : Grid.Law}
    {N C R b η H : ℝ} {d : ℕ} {t j : Fin 3}

open NonGaussian (betaChi)

theorem angular_estimate :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ C D E P : ℝ, 0 ≤ C → 40 ≤ E → ∀ᶠ N : ℝ in atTop,
      ∀ (β : ℝ) (ν : Grid.Law) (R : ℝ) (m : ℕ) (V : Signal),
        Row β ν → exp (N^200) ≤ R → (m : ℝ) ≤ 2 * N^α →
        Reflection V N E → Atlas ν V R N C → Slides V R N D →
        Shear.Curves ν R N m P → PlaneBound ν R N m := by
  obtain ⟨α, hα, hα', ht⟩ := Harmonic.growing_orders
  refine ⟨α, hα, hα', fun C D E P hc he => ?_⟩
  have he₀ : 0 ≤ E := by linarith only [he]
  filter_upwards [ht E P he₀, Shear.remainder D, eventually_ge_atTop 2000,
    eventually_ge_atTop (16*(C+126))]
    with N hh hr hN hC β ν R m V hν hR hm hf ha hs hv
  have hd := hf.doubleConvex he₀ (by linarith only [hN])
  exact hh β ν R m _ _ hν hm hd
    (comparison hN hc hC he hr ha hs (hf.exact he₀) hd)
    (ha.readings hN hc hC hR) hv

end Angular

end

section

variable {β : ℝ}

open Critical NonGaussian Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open Scaling QFTInfra.Field.CorrelationFunction
open Real (exp)
open Grid (Law)

variable {ν : Grid.Law} {B R : ℝ}

namespace Angular
open Stress.Fixed.Construction.Mesh.Rotation.Angular

private theorem remaining_axis (t j : Fin 3) (h : t ≠ j) :
    ∃ k : Fin 3, t ≠ k ∧ j ≠ k := by
  fin_cases t <;> fin_cases j <;> first | contradiction | decide

theorem frames (hν : Row β ν) (hB : 0 < B)
    (hb : Cone.Pinch.Rows ν B) (hc : Spectrum.HasCut ν R) :
    Nonempty (Frames ν R (Real.sqrt (2*B))) := by
  have hf (t j : Fin 3) (h : t ≠ j) : Nonempty (Frame ν R (Real.sqrt (2*B)) t j) := by
    obtain ⟨k,htk,hjk⟩ := remaining_axis t j h
    obtain ⟨H,hg,hi,hh,K,ht,hk,L,D,π,hc'⟩ := hc t j k h htk hjk
    exact ⟨@Frame.mk ν R (Real.sqrt (2*B)) t j k h htk hjk H hg hi hh K ht hk L D π hc'
      ((Cone.Pinch.Rows.cut hb) hν hB L hc')⟩
  exact ⟨fun t j h => Classical.choice (hf t j h)⟩

/-- A single exponent works for every lattice law and sandwich constant. -/
theorem frame_estimate :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ A : ℝ, 0 < A →
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R →
    ∀ (β : ℝ) (ν : Grid.Law), Row β ν → Frames ν R A →
    ∀ m : ℕ, (m:ℝ) ≤ 2*N^α → PlaneBound ν R N m := by
  obtain ⟨α,hα,hα',he⟩ := angular_estimate
  refine ⟨α,hα,hα',fun A hA => ?_⟩
  filter_upwards [eventually_ge_atTop (2000:ℝ), eventually_ge_atTop A, localCharts A hA,
    atlas 1000 (by norm_num), Shear.curves A hA,
    he (1000+1) 1000 10000 1000 (by norm_num) (by norm_num)]
    with N hN ha hc hb hg ht R hR β ν hν P m hm
  have hn : 1 ≤ N := by linarith only [hN]
  have hs : N^α ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hn hα'.le).trans_eq (Real.rpow_one _)
  exact ht β ν R m _ hν hR hm (reflection P hν hN hR hA ha)
    (hb R hR β ν _ hν (hc R hR β ν hν P)) (slides_of_frame P hν hN hR hA ha)
    (hg R hR β ν hν P m (hm.trans (by linarith only [hs])))

end Angular

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation
end
