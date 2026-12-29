module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Translation.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The moving two-vector and its time derivative change at a
uniform square-root rate in the spin mean. Over a whole fine
input box the coefficient is polynomial in its width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing)
open Observation (generator)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {d : Spacing} {x : ℝ}
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

theorem Square.vector {F : Ω → Fin 2 → ℝ} {C : ℝ}
    (h : ∀ i, Square ν (fun σ => F σ i) C) :
    Square ν (fun σ => ‖F σ‖) (2*C) := by
  have hc : Continuous F := continuous_pi fun i => (h i).continuous
  refine ⟨hc.norm,?_⟩
  have hi := integrable_finsetSum Finset.univ (f := fun i σ => (F σ i)^2)
    (fun i _ => (h i).integrable)
  refine (integral_mono ((hc.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    hi (fun σ => ?_)).trans ?_
  · let D := ∑ i, (F σ i)^2
    have hd : 0 ≤ D := Finset.sum_nonneg fun i _ => sq_nonneg _
    have he : ‖F σ‖ ≤ Real.sqrt D := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
        (Real.le_sqrt (norm_nonneg _) hd).mpr ?_
      rw [Real.norm_eq_abs,sq_abs]
      exact Finset.single_le_sum (f := fun i => (F σ i)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (Real.sq_sqrt hd)
  rw [integral_finsetSum _ (fun i _ => (h i).integrable),Fin.sum_univ_two,two_mul]
  exact add_le_add (h 0).bound (h 1).bound

theorem vector_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (d : Spacing) (ψ : RealTest) :
    ∃ C ≥ (1:ℝ), ∃ T : ℝ, ∀ {s u : ℝ}, T < s → T < u →
    ∀ {M : ℕ} {i : Site}, i ∈ box M →
      let B := C*(width M:ℝ)^12
      let X := fun t (σ : Ω) => Flow.signal ν S p d ψ t σ i
      let V := fun t (σ : Ω) => Flow.tangent ν S p d ψ t σ i
      Continuous (X s) ∧ Continuous (X u) ∧ Continuous (V s) ∧ Continuous (V u) ∧
      Square ν (fun σ => ‖V u σ‖) B ∧
      Square ν (fun σ => ‖X s σ-X u σ‖) (B*|s-u|) ∧
      Square ν (fun σ => ‖V s σ-V u σ‖) (B*|s-u|) := by
  obtain ⟨D,hD,hm⟩ := moments hν hS hp d
  obtain ⟨Q,hQ,hq⟩ := shifted_sizes ψ
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hm.and (Observation.eventually_pos hν hS hp))
  let C := 10*(D*Q^2)+1
  refine ⟨C,le_add_of_nonneg_left (by positivity),T,?_⟩
  intro s u hs hu M i hi B X V
  let f := Seed.shifted i ψ
  let W := (width M:ℝ)
  have hw : 1 + ‖i‖ ≤ W := by
    have h := mem_box_norm.mp hi
    unfold W width
    push_cast
    linarith only [h,Nat.cast_nonneg (α := ℝ) M]
  have hq' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖i‖) hw 6) hQ
  let K := D*(Q*W^6)^2
  have h₁ : 2*(5*K) ≤ B := by
    change _ ≤ C*W^12
    have hh : 0 ≤ W^12 := by positivity
    unfold K C
    linarith only [hh]
  have h₂ : 2*K ≤ B := by
    have hk : 0 ≤ K := by unfold K; positivity
    linarith only [hk,h₁]
  obtain ⟨ha,hb,hc⟩ := hq i
  have h (t : ℝ) (ht : T < t) (j : Fin 2) :
      Square ν (Seed.input ν S p d j f t) K ∧ Square ν (Seed.velocity ν S p d j f t) K ∧
      Square ν (acceleration ν S p d j f t) K :=
    (hT t ht.le).1 j f _ (ha.trans hq') (hb.trans hq') (hc.trans hq')
  refine ⟨continuous_pi fun j => (h s hs j).1.continuous,
    continuous_pi fun j => (h u hu j).1.continuous,
    continuous_pi fun j => (h s hs j).2.1.continuous,
    continuous_pi fun j => (h u hu j).2.1.continuous,
    ?_,?_,?_⟩
  · exact (Square.vector (F := V u) (fun j => (h u hu j).2.1)).mono h₂
  · have hs' := (mul_le_mul_of_nonneg_right h₁ (abs_nonneg (s-u)))
    rw [mul_assoc 2] at hs'
    refine (Square.vector (F := fun σ => X s σ-X u σ) (fun j => ?_)).mono hs'
    apply squared_difference (F := Seed.input ν S p d j f) (D := Seed.velocity ν S p d j f)
      _ hs hu
    intro t ht
    have hm := (hT t ht.le).2
    exact ⟨(h t ht j).1,(h t ht j).2.1,fun σ =>
      ⟨Seed.continuousAt_input hS d j f hm σ,Seed.continuousAt_velocity hS d j f hm σ,
        Seed.input_derivative hS d j f hm σ⟩⟩
  · have hs' := (mul_le_mul_of_nonneg_right h₁ (abs_nonneg (s-u)))
    rw [mul_assoc 2] at hs'
    refine (Square.vector (F := fun σ => V s σ-V u σ) (fun j => ?_)).mono hs'
    apply squared_difference (F := Seed.velocity ν S p d j f) (D := acceleration ν S p d j f)
      _ hs hu
    intro t ht
    have hm := (hT t ht.le).2
    exact ⟨(h t ht j).2.1,(h t ht j).2.2,fun σ =>
      ⟨Seed.continuousAt_velocity hS d j f hm σ,acceleration_continuous hS hm d j f σ,
        velocity_deriv hS hm d j f σ⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
