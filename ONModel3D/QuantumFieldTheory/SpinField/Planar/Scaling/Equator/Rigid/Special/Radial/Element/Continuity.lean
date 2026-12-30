module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Average
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Coincident times across the two words cause no singularity because the
first word is reflected and the second is beyond the central table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian Metric Set QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open Critical.Rotation (Plane)
open Axis.Margin.PlaneWord (coordinates continuous_coordinates planeIntegral continuous_spatialWeight
  spatialWeight_zero isOpen_injective_times)
open Axis.Purity.Insert (Grid)
open Selection.Network.Mobius (Table)

variable {m n : ℕ} {a b δ : ℝ}

def timeDomain (m n : ℕ) : Set (Fin (m+n) → ℝ) :=
  {u | (∀ i, 0 < u i) ∧ Function.Injective (u ∘ Fin.castAdd n) ∧ Function.Injective (u ∘ Fin.natAdd m)}

theorem open_timeDomain (m n : ℕ) : IsOpen (timeDomain m n) := by
  have h : IsOpen {u : Fin (m+n) → ℝ | ∀ i, 0 < u i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  exact h.inter (((isOpen_injective_times m).preimage
    (show Continuous (fun u : Fin (m+n) → ℝ => u ∘ Fin.castAdd n) from
      continuous_pi fun i => continuous_apply _)).inter
    ((isOpen_injective_times n).preimage
      (show Continuous (fun u : Fin (m+n) → ℝ => u ∘ Fin.natAdd m) from
        continuous_pi fun i => continuous_apply _)))

theorem append_mem_domain {s : Fin m → ℝ} {t : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 < t i) (hj : Function.Injective t) :
    Fin.append s t ∈ timeDomain m n := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hs j
    | right j => simpa only [Fin.append_right] using ht j
  · simpa only [Function.comp_def, Fin.append_left] using hi
  · simpa only [Function.comp_def, Fin.append_right] using hj

theorem marks_safe_times {u : Fin (m+n) → ℝ} (hu : u ∈ timeDomain m n)
    (y : Fin (m+n) → Plane) (z : ℂ) (hδ : 0 ≤ δ) (ha : 16*δ < a) (hb : 16*δ < b) :
    let x := coordinates (m+n) (u,y)
    Function.Injective (marks m n z a b x) ∧
      ∀ j, marks m n z a b x j ∉ (fun v => v + clockPoint a) '' ball 0 δ := by
  have h (i) : coordinates (m+n) (u,y) i 0 = u i :=
    congrArg Prod.fst (Axis.Reading.event.apply_symm_apply (u i, y i))
  have hp : planePoint (-z) 0 = 0 := rfl
  constructor
  · refine Fin.append_injective_iff.mpr ⟨?_, ?_, ?_⟩
    · intro i j he
      exact hu.2.1 (congrArg Prod.fst (Axis.Reading.event.symm.injective (add_left_cancel (reverse_injective he))))
    · intro i j he
      exact hu.2.2 (congrArg Prod.fst (Axis.Reading.event.symm.injective (add_left_cancel (add_left_cancel he))))
    intro i j he
    have he' := congrFun he 0
    simp only [reverseTime, ite_true, Pi.add_apply, clockPoint_zero, hp, zero_add, h] at he'
    linarith [hu.1 (Fin.castAdd n i), hu.1 (Fin.natAdd m j)]
  · intro i
    rintro ⟨v, hv, he⟩
    have hl := abs_lt.mp ((norm_le_pi_norm v 0).trans_lt (mem_ball_zero_iff.mp hv))
    have he' := congrFun he 0
    cases i using Fin.addCases with
    | left j =>
      simp only [marks, Fin.append_left, reverseTime, ite_true, Pi.add_apply, clockPoint_zero, hp, zero_add, h] at he'
      linarith [hu.1 (Fin.castAdd n j)]
    | right j =>
      simp only [marks, Fin.append_right, Pi.add_apply, clockPoint_zero, hp, zero_add, h] at he'
      linarith [hu.1 (Fin.natAdd m j)]

theorem continuous_marks (m n : ℕ) (z : ℂ) (a b : ℝ) : Continuous (marks m n z a b) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.addCases with
  | left j =>
    simp only [marks, Fin.append_left]
    exact continuous_reverseTime.comp (continuous_const.add (continuous_apply _))
  | right j =>
    simp only [marks, Fin.append_right]
    exact continuous_const.add (continuous_const.add (continuous_apply _))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)

theorem continuous_plane (m n : ℕ) (l : Fin (m+n) → Fin 2) {ψ : Fin (m+n) → Plane → ℝ}
    (hψ : ∀ i, Continuous (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i))
    {Z : Table} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (hb : 16*δ < b) (z : ℂ) :
    ContinuousOn (planeIntegral (coefficient g.Q m n l Z z a b) ψ) (timeDomain m n) := by
  refine continuousOn_integral_of_compact_support (isCompact_univ_pi hc) ?_ ?_
  · intro p hp
    obtain ⟨hi, hv⟩ := marks_safe_times hp.1 p.2 z hδ ha hb
    have h := (continuous_marks m n z a b).comp (continuous_coordinates _)
    have hk := tends_value g (Table.clean_place _ hZ) l hi hv (h.tendsto p)
    exact ContinuousAt.continuousWithinAt ((tendsto_const_nhds.mul hk).mul
      (((continuous_spatialWeight hψ).comp continuous_snd).tendsto p))
  · intro _ x _ hx
    rw [spatialWeight_zero hx, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
