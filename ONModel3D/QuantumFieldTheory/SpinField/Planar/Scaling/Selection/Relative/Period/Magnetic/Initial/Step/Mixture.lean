module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Step
import Mathlib.Tactic.Ring

/-! A linear combination of the local letters at each active site
computes the product of the corresponding private means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step

open MeasureTheory Network Network.Flow Finset Critical
open Slot (Mass)
open Reference (Reader)
open UniqueCFT.Report (Law)
open Report (Mode read colors)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u : ℝ}
    {n : ℕ} {μ : FieldLaw 2} {Z : Field 2 → ℝ}
    {v : Fin n → Field 2 → Field 2} {Y : A → Mass F u} {T : Reader A}

def raw (mark : Fin 2 → A → ℝ) (Y : A → Mass F u) (j : Mode A) : Mass F u :=
  ∑ a, read mark a j • Y a

theorem raw_color (mark : Fin 2 → A → ℝ) (Y : A → Mass F u) (i : Fin 2) :
    raw mark Y (.inl i) = colors mark Y i := (Report.colors_apply _ _ _).symm

theorem raw_letter (mark : Fin 2 → A → ℝ) (Y : A → Mass F u) (a : A) :
    raw mark Y (.inr a) = Y a := by
  simp [raw,Report.read,ite_smul]

def privateMean (T : Reader A) (v : Fin n → Field 2 → Field 2)
    (mark : Fin 2 → A → ℝ) (j : Fin n → Mode A) (ω : Field 2) :=
  ∏ i, (T.law (v i ω)).mean (fun a => read mark a (j i))

theorem mixture (A₀ : Mass F u [×n]→L[ℝ] ℝ)
    (hv : ∀ i, MeasurePreserving (v i) μ.toMeasure μ.toMeasure)
    (hZ : Moments μ Z)
    (hy : ∀ a : Fin n → A, A₀ (fun i => Y (a i)) =
      ∫ ω, (∏ i, (T.law (v i ω)).mass (a i)) * Z ω ∂μ.toMeasure)
    (mark : Fin 2 → A → ℝ) (j : Fin n → Mode A) :
    A₀ (fun i => raw mark Y (j i)) =
      ∫ ω, privateMean T v mark j ω * Z ω ∂μ.toMeasure := by
  let c := fun a : Fin n → A => ∏ i, read mark (a i) (j i)
  let b := fun (a : Fin n → A) (ω : Field 2) => ∏ i, (T.law (v i ω)).mass (a i)
  have hb (a : Fin n → A) : Moments μ (b a) :=
    Moments.prod _ (X := fun i ω => (T.law (v i ω)).mass (a i))
      (fun i => (reader_moments _ T (a i)).view (hv i))
  have hi (a) : Integrable (fun ω => c a * (b a ω * Z ω)) μ.toMeasure :=
    ((hb a).square.integrable_mul hZ.square).const_mul _
  unfold raw
  rw [ContinuousMultilinearMap.map_sum]
  refine Eq.trans ?_ ((integral_finsetSum univ (fun a _ => hi a)).symm.trans ?_)
  · refine sum_congr rfl fun a _ => ?_
    rw [A₀.map_smul_univ (fun i => read mark (a i) (j i)) (fun i => Y (a i)),hy,
      smul_eq_mul,integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [privateMean,Law.mean,Fintype.prod_sum,sum_mul,prod_mul_distrib,c,b]
  exact sum_congr rfl fun _ _ => by ring

theorem private_integrable (hv : ∀ i, MeasurePreserving (v i) μ.toMeasure μ.toMeasure)
    (hZ : Moments μ Z) (T : Reader A) (mark : Fin 2 → A → ℝ) (j : Fin n → Mode A) :
    Integrable (fun ω => privateMean T v mark j ω * Z ω) μ.toMeasure := by
  simp only [privateMean,Law.mean,Fintype.prod_sum,sum_mul,prod_mul_distrib]
  refine integrable_finsetSum _ fun a _ => ?_
  have hb := Moments.prod univ (X := fun i ω => (T.law (v i ω)).mass (a i))
    (fun i => (reader_moments _ T (a i)).view (hv i))
  exact (hb.square.mul_const _).integrable_mul hZ.square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step
end
