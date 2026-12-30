module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Row

/-! A nonnegative local cost in the trial is controlled by the
diagonal trial. Both bounds use the same factor of domination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- Use local row control in windows fully contained in the updated
region and column control in the other windows. -/
theorem Admissible.local_cost (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hp : Homogeneous p) {r b : ℕ} {D : ℝ} {ξ : Word A R → Word A R → ℝ}
    (hξ : Admissible p m r n D ξ) (hu : u ≤ R) (hr : r + 2*m ≤ u)
    (hv : v ∈ box n) (hw : move v (box m) ⊆ box R)
    (hb : b + (t+1)^3*t ≤ m) {F : Word A R → Ω → ℝ}
    (hF : ∀ x, IsBoundedObservable (F x)) (hf : LocalRead L b v F) (hn : ∀ x σ, 0 ≤ F x σ) :
    (∑ x, ∑ z, ξ x z * ∫ σ, F x σ ∂draw ν p P u t x z) ≤
      D * ∑ x, entries p (box R) x * ∫ σ, F x σ ∂draw ν p P u t x x := by
  let G (x : Word A R) := ∫ σ, F x σ ∂draw ν p P u t x x
  have hg (x) : 0 ≤ G x := integral_nonneg (hn x)
  by_cases hc : move v (box m) ⊆ box u
  · refine le_trans ?_ (hξ.left hp hv hw hg fun x y hxy =>
      draw_range hν h hu hw hxy (.inr hc) hb hF hf)
    refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_)
    exact congrArg (ξ x z * ·) (draw_range hν h hu hw (fun _ _ => rfl) (.inr hc) hb hF hf)
  refine le_trans ?_ (hξ.right hg)
  refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_)
  by_cases hzero : ξ x z = 0
  · rw [hzero,zero_mul,zero_mul]
  have he := disjoint_left.mp (misses_inner hr hc)
  exact congrArg (ξ x z * ·) (draw_range hν h hu hw
    (fun j hj => hξ.outer x z hzero j (he hj)) (.inl rfl) hb hF hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
