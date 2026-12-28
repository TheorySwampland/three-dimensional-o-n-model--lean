module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Balance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Basis

/-! A Cartesian reading on one free lattice row is a finite
linear combination of neutral charges. All rows can have
different temperatures, and coincident lattice sites are allowed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open Equator.Rigid.Reflect (channel scaled plus minus order count sorted)
open Stress.Fusion.Charge (mode signs mode_spinMoment)
open Stress.Fusion.Cartesian (modes group_map mode_product)
open Stress.Fusion.Odd (wave coeff wave_expand wave_continuous)
open Length.Return (Active)

variable {ν : State} {n : ℕ} (hν : Active ν)

include hν

private theorem wave_eq (b : Fin n → Bool) (y : Fin n → Site) :
    (∫ σ, wave b y σ ∂ν.toMeasure) =
      ((siteMoment ν ((plus b).map y) ((minus b).map y)).re : ℂ) := by
  rw [← Length.Newton.Reconstruction.siteMoment_real hν,plus,minus,
    ← group_map,← group_map,Function.comp_id,siteMoment]
  apply integral_congr_ae
  filter_upwards with σ
  rw [wave,mode_product y b true]
  simp [modes,mode]
  simp only [map_list_prod,List.map_map,Function.comp_def]

theorem charge (r : ℝ) (f : Point 2 → Site) (b : Fin n → Bool) (x : Config 2 n) :
    channel (scaled ν r f) b x = r ^ n *
      (siteMoment ν ((plus b).map (f ∘ x)) ((minus b).map (f ∘ x))).re := by
  have he := congrArg Complex.re (wave_eq hν b (f ∘ x))
  unfold wave at he
  rw [mode_spinMoment,Complex.ofReal_re] at he
  rw [← he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expand (r : ℝ) (f : Point 2 → Site) (l : Fin n → Fin 2) (x : Config 2 n) :
    scaled ν r f n l x = ∑ b : Fin n → Bool, (coeff l b).re * channel (scaled ν r f) b x := by
  have he := Stress.Fusion.Odd.read_sum ν (coeff l) (fun b => wave b (f ∘ x))
    (fun b => wave_continuous b (f ∘ x))
    (fun b => (siteMoment ν ((plus b).map (f ∘ x)) ((minus b).map (f ∘ x))).re)
    (fun b => wave_eq hν b (f ∘ x))
  simp_rw [← wave_expand] at he
  rw [integral_complex_ofReal,Complex.ofReal_re] at he
  simp only [charge hν]
  change r ^ n * (∫ σ, ∏ i, (σ ((f ∘ x) i)).val (l i) ∂ν.toMeasure) = _
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sort (r : ℝ) (f : Point 2 → Site) (b : Fin n → Bool) (x : Config 2 n) :
    channel (scaled ν r f) b x =
      channel (scaled ν r f) (signs (plus b).length (minus b).length) (x ∘ order b) := by
  rw [charge hν,order,sorted,count b]

theorem unbalanced (r : ℝ) (f : Point 2 → Site) {b : Fin n → Bool}
    (hb : (plus b).length ≠ (minus b).length) (x : Config 2 n) :
    channel (scaled ν r f) b x = 0 := by
  rw [charge hν,Length.Newton.Reconstruction.siteMoment_unbalanced hν
    (by simpa only [List.length_map] using hb)]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse
