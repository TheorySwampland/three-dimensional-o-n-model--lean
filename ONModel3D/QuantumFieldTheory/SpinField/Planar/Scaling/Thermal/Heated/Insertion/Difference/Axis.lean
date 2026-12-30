module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Detection by the mirrors of any axis. Exchanging the axes keeps the
prediction in a cube, and turns the mirrors of the third axis into the
mirrors of the chosen axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical MeasureTheory Filter StatisticalMechanics
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Stress.Fixed.Shell (mirror)
open Detect (Row prediction)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The exchange of the axis i with the third axis and a total reflection. -/
def exchange (i : Fin 3) : Site → Site :=
  signedPermutation (Equiv.swap i 2) (Stress.direction ∘ fun _ => false)

theorem exchange_apply (i : Fin 3) (x : Site) (j : Fin 3) :
    exchange i x j = -x (Equiv.swap i 2 j) := by
  simp [exchange,signedPermutation,Stress.direction]

theorem exchange_exchange (i : Fin 3) (x : Site) : exchange i (exchange i x) = x := by
  funext j
  rw [exchange_apply,exchange_apply,neg_neg,Equiv.swap_apply_self]

private theorem conjugate (i : Fin 3) (h : ℕ) (x : Site) :
    axisReflection 2 (2*h) (exchange i x) = exchange i (axisReflection i (-((2*h : ℕ):ℤ)) x) := by
  funext j
  by_cases hj : j = 2
  · subst hj
    rw [exchange_apply,Equiv.swap_apply_right]
    simp [axisReflection,exchange_apply]
    ring_nf
  have hj' : Equiv.swap i 2 j ≠ i := fun he => hj (by
    rw [← Equiv.swap_apply_self i 2 j,he,Equiv.swap_apply_left])
  rw [exchange_apply]
  simp only [axisReflection,Function.update_of_ne hj,Function.update_of_ne hj',exchange_apply]

theorem mirror_exchange (hν : Row β ν) {X : Observable} (hX : Continuous X) (i : Fin 3) (h : ℕ) :
    mirror ν (fun σ => X (σ ∘ exchange i)) h = Real.sqrt (pairing ν i X (2*h)) := by
  have hm : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ exchange i)
      ν.toMeasure ν.toMeasure := hν.reflected.cubic _ _ fun _ => by simp [Stress.direction]
  have hc : Continuous fun σ : SpinConfiguration 2 =>
      X σ * X (σ ∘ axisReflection i (-((2*h : ℕ):ℤ))) :=
    hX.mul (hX.comp (continuous_pi fun x => continuous_apply _))
  rw [mirror,pairing]
  congr 1
  have he := integral_map hm.aemeasurable (f := fun σ : SpinConfiguration 2 =>
    X σ * X (σ ∘ axisReflection i (-((2*h : ℕ):ℤ)))) hc.measurable.aestronglyMeasurable
  rw [hm.map_eq] at he
  rw [he]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change X (σ ∘ exchange i) * X ((σ ∘ axisReflection 2 (2*h)) ∘ exchange i) =
    X (σ ∘ exchange i) * X ((σ ∘ exchange i) ∘ axisReflection i (-((2*h : ℕ):ℤ)))
  congr 2
  funext x
  exact congrArg σ (conjugate i h x)

private theorem exchange_box (i : Fin 3) {r : ℕ} {x : Site} (hx : x ∈ box r) :
    exchange i x ∈ box r := by
  refine Fintype.mem_piFinset.mpr fun j => ?_
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx (Equiv.swap i 2 j))
  rw [exchange_apply,Finset.mem_Icc]
  omega

/-- Detection from the pairings along one axis. -/
theorem transfer_axis {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ (i : Fin 3) (r L : ℕ) (X : Observable) (A : ℝ), 1 ≤ r → 2*r ≤ L → Continuous X →
        DependsOn X (box r : Set Site) → 0 ≤ A →
        (∀ h : ℕ, 2*r ≤ h → h ≤ L → (h:ℝ)^q * Real.sqrt (pairing ν i X (2*h)) ≤ A) →
        (L:ℝ)^q * prediction β X L ≤ C * ((r:ℝ)^q * prediction β X r + A) := by
  obtain ⟨C,hC,h⟩ := Detect.transfer Current.bounded_twist hq
  refine ⟨C,hC,fun β ν hν i r L X A hr hL hX hd hA hm => ?_⟩
  let Y : Observable := fun σ => X (σ ∘ exchange i)
  have hY : Continuous Y := hX.comp (continuous_pi fun x => continuous_apply _)
  have hYd : DependsOn Y (box r : Set Site) := fun σ τ he =>
    hd fun x hx => he _ (exchange_box i hx)
  have hp (n : ℕ) : prediction β Y n = prediction β X n :=
    Detect.prediction_signed hX.measurable n (Equiv.swap i 2) fun _ => false
  have hh := h β ν hν r L Y A hr hL hY hYd hA fun n hn hn' => by
    rw [mirror_exchange hν hX]
    exact hm n hn hn'
  rwa [hp,hp] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
