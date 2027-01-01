module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Normalization

/-! For each chosen set of legs one second moment on the small
free cube per leg suffices, with no dependence of the required
local integrability exponent on the number of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube

open MeasureTheory NonGaussian Finset
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics (shift)
open scoped Topology Classical

variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : I → ℕ} {x : I → Site} {F G : I → Observable} {H : Observable}
    {A C : ℝ} {i j : I}

open Meet.Marker (Second word mix)

def Good (s : ℕ) (F : Observable) (B : ℝ) :=
  Continuous F ∧ DependsOn F (box s : Set Site) ∧ avg s (fun σ => F σ^2) ≤ B^2

def Cost (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) :=
  ∀ {I : Type} {s : I → ℕ} {x : I → Site} {F : I → Observable} {B : ℝ},
    Clear s x → (∀ i, Good (s i) (F i) B) → ∀ t : Finset I,
    Second ν.toMeasure (word t (shifted x F)) ((C*B)^t.card)

theorem cost (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C ≥ (1:ℝ), Cost ν C := by
  obtain ⟨C,hC,he⟩ := product hν ht
  refine ⟨1+C,le_add_of_nonneg_right hC.le,?_⟩
  intro I s x F B h hf t
  let Z (i : I) (σ : SpinConfiguration 2) := F i σ ^ 2
  have hz (i) : Local (s i) (Z i) :=
    ⟨(hf i).1.pow _,fun _ _ hx => congrArg (· ^ 2) ((hf i).2.1 hx), fun _ => sq_nonneg _⟩
  have hu : Continuous (word t (shifted x F)) :=
    continuous_finsetProd t fun i _ => (hf i).1.comp (StatisticalMechanics.continuous_shift _)
  have hi := (IsBoundedObservable.of_continuous hu)
  refine ⟨MemLp.of_bound hu.measurable.aestronglyMeasurable hi.2.choose
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hi.2.choose_spec σ)),?_⟩
  have hm (σ : SpinConfiguration 2) :
      word t (shifted x F) σ ^ 2 = ∏ i ∈ t, shifted x Z i σ :=
    (Finset.prod_pow ..).symm
  simp_rw [hm]
  refine (he h hz t).trans ?_
  have hv := prod_le_prod₀ (s := t) (fun i _ =>
    show 0 ≤ avg (s i) (Z i) from integral_nonneg (hz i).2.2) (fun i _ => (hf i).2.2)
  rw [prod_const] at hv
  rw [← pow_mul,mul_comm t.card,pow_mul,mul_pow,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ hC.le (by nlinarith : C ≤ (1+C)^2) _) hv
    (prod_nonneg fun i _ => integral_nonneg (hz i).2.2) (pow_nonneg (sq_nonneg _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
