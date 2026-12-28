module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Basis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Basis

/-! On the lattice, resolve every real word into signed charge
expectations. The unbalanced terms vanish and each balanced term is
a reordering of the same positive reading. All formulae keep repeated
sites, which can occur on a coarse mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation
open Stress.Fusion.Charge (signs coefficient mode_spinMoment list_word)
open Stress.Fusion.Cartesian (group length_group group_map mode_product modes_integral)
open Stress.Fusion.Odd (wave coeff wave_expand wave_continuous)
open scoped Topology

variable {ν : State} {n : ℕ} {K : Kernel 2} {r : ℝ} {f : Point 2 → Site}

def channel (K : Kernel 2) (b : Fin n → Bool) (x : Config 2 n) :=
  ∑ l : Fin n → Fin 2, coefficient b l * K n l x

def scaled (ν : State) (r : ℝ) (f : Point 2 → Site) : Kernel 2 :=
  fun n l x => r ^ n * spinMoment ν l (f ∘ x)

def LatticeWord (ν : State) (K : Kernel 2) : Prop :=
  ∃ r f, K = scaled ν r f

def plus (b : Fin n → Bool) := group id b true

def minus (b : Fin n → Bool) := group id b false

def order (b : Fin n → Bool) := Fin.append (plus b).get (minus b).get

theorem count (b : Fin n → Bool) : (plus b).length + (minus b).length = n :=
  length_group id b true

theorem sorted (ν : State) (r : ℝ) (f : Point 2 → Site)
    (P N : List (Fin n)) (x : Config 2 n) :
    channel (scaled ν r f) (signs P.length N.length) (x ∘ Fin.append P.get N.get) =
      r ^ (P.length + N.length) * (siteMoment ν (P.map (f ∘ x)) (N.map (f ∘ x))).re := by
  let y := f ∘ x
  have h := mode_spinMoment ν (y ∘ Fin.append P.get N.get) (signs P.length N.length)
  simp only [Function.comp_apply, list_word] at h
  rw [siteMoment, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (hν : IsFreeBoundaryState betaChi ν)

include hν

private theorem wave_eq (b : Fin n → Bool) (y : Fin n → Site) :
    (∫ σ, wave b y σ ∂ν.toMeasure) =
      ((siteMoment ν ((plus b).map y) ((minus b).map y)).re : ℂ) := by
  rw [plus, minus, ← group_map, ← group_map, Function.comp_id, ← modes_integral hν true]
  exact integral_congr_ae (Eventually.of_forall (mode_product y b true))

theorem channel_eq (r : ℝ) (f : Point 2 → Site) (b : Fin n → Bool) (x : Config 2 n) :
    channel (scaled ν r f) b x = r ^ n *
      (siteMoment ν ((plus b).map (f ∘ x)) ((minus b).map (f ∘ x))).re := by
  have he := congrArg Complex.re (wave_eq hν b (f ∘ x))
  unfold wave at he
  rw [mode_spinMoment, Complex.ofReal_re] at he
  rw [← he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem LatticeWord.expand (h : LatticeWord ν K) (l : Fin n → Fin 2) (x : Config 2 n) :
    K n l x = ∑ b : Fin n → Bool, (coeff l b).re * channel K b x := by
  obtain ⟨r, f, rfl⟩ := h
  have he := Stress.Fusion.Odd.read_sum ν (coeff l) (fun b => wave b (f ∘ x))
    (fun b => wave_continuous b (f ∘ x))
    (fun b => (siteMoment ν ((plus b).map (f ∘ x)) ((minus b).map (f ∘ x))).re)
    (fun b => wave_eq hν b (f ∘ x))
  simp_rw [← wave_expand] at he
  rw [integral_complex_ofReal, Complex.ofReal_re] at he
  simp only [channel_eq hν]
  change r ^ n * (∫ σ, ∏ i, (σ ((f ∘ x) i)).val (l i) ∂ν.toMeasure) = _
  rw [he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem LatticeWord.sort (h : LatticeWord ν K) (b : Fin n → Bool) (x : Config 2 n) :
    channel K b x =
      channel K (signs (plus b).length (minus b).length) (x ∘ order b) := by
  obtain ⟨r, f, rfl⟩ := h
  rw [channel_eq hν, order, sorted, count b]

theorem LatticeWord.unbalanced (h : LatticeWord ν K) {b : Fin n → Bool}
    (hb : (plus b).length ≠ (minus b).length) (x : Config 2 n) : channel K b x = 0 := by
  obtain ⟨r, f, rfl⟩ := h
  rw [channel_eq hν, siteMoment_unbalanced hν (by simpa only [List.length_map] using hb)]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
