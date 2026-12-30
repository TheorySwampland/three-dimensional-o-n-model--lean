module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Smooth
import Mathlib.Tactic.FinCases

/-! The vacuum endpoint is the empty word. This leaves the reflected word
and the table translated to time a. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian Metric QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open Selection.Network.Mobius (Table)
open Axis.Purity.Insert (Grid)
open Equator.Loop.Time.Light.Plane (nested_le origin)
open Planar.Recovery.Plane (Realization project vacuum vacuum_ae)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open Planar.Recovery.Plane.Cone.Physical (translation)

variable {m : ℕ}

private theorem append_zero {α : Type*} (f : Fin m → α) (q : Fin 0 → α) : Fin.append f q = f :=
  Fin.append_right_nil f q rfl

private theorem marks_zero (a b : ℝ) (x : Config 2 (m+0)) :
    marks m 0 0 a b x = reverseTime 2 ∘ x := by
  have hz : planePoint (-0) = 0 := by
    funext j
    fin_cases j <;> simp [planePoint]
  rw [marks, append_zero]
  funext i
  rw [hz, zero_add]
  rfl

private theorem vacuum_entry (Q : FieldLaw 2) (l : Fin m → Fin 2) (f : Fin m → RealTest)
    (Z : Table) (a b : ℝ) :
    (∫ x : Config 2 (m+0), (∏ i, Fin.append f Fin.elim0 i (x i)) *
      coefficient Q m 0 (Fin.append l Fin.elim0) Z 0 a b x) = wordEntry Q l f a Z := by
  simp only [coefficient, append_zero, marks_zero, wordEntry, clockPoint]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)

/-- The vacuum matrix element for every clean table and every smooth future word. -/
theorem smooth_vacuum : SmoothVacuum g hW J₀ := by
  intro m l f hc hp hd u hu δ a b Z hδ hZ ha hb
  have hq : Admissible (n := 0) Fin.elim0 :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun {i} => i.elim0⟩
  have hv : ⇑(vacuum g.Q).val =ᵐ[g.Q.toMeasure] evaluate (tests (m := 0) Fin.elim0 Fin.elim0) := by
    filter_upwards [vacuum_ae g.Q] with w hw
    simp only [hw, evaluate, Fin.prod_univ_zero, Complex.ofReal_one]
  have h := smooth g hW r hn l (f := f) ⟨hc,hp,hd⟩ Fin.elim0 hq (u := u) hu hv hδ.le hZ ha hb 0
  have hR : R₀ (0,-0) = 1 := by rw [neg_zero]; exact (travel_shift _).zero
  have hj : J₀ (project g.Q (vacuum g.Q).val) = origin hν (nested_le U hW) g.tends := by
    rw [show project g.Q (vacuum g.Q).val = vacuum g.Q from
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _]
    exact j_vacuum r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
  rw [hR, hj, vacuum_entry] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
