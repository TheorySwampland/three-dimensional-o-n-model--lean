module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Norm

/-! # Uniform geometric growth along the inserted word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {z : Point 2} {Δ : ℝ}

private theorem iter_control (hd : 1/2 < Δ) (hz : radius z = 1/2) (i : Fin 2)
    (a : Word) {b : Fin a.length → ℝ} (hb : Control Δ a b) (m : ℕ) :
    let v := (step hz i)^[m] a
    v.length = a.length + m ∧
      ∃ d : Fin v.length → ℝ, Control Δ v d ∧ (∏ j, d j) = ∏ j, b j := by
  induction m with
  | zero => exact ⟨rfl, b, hb, rfl⟩
  | succ m ih =>
    obtain ⟨hm, d, hd', he⟩ := ih
    dsimp only
    rw [Function.iterate_succ_apply']
    refine ⟨congrArg Nat.succ hm, _, hd'.next hd hz i, ?_⟩
    rw [Fin.prod_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, one_mul] using he

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z₀ : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
  {G : ScalarStressKernel 2 (Fin 2)}

theorem iterate_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z₀ μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ))
    (hz : radius z = 1/2) (i : Fin 2) (a : Word) :
    ∃ B : ℝ, ∀ m : ℕ, ‖basis G Δ (((step hz i)^[m]) a)‖ ≤ B * price Δ ^ m := by
  obtain ⟨b, hb⟩ := control (by linarith only [h.lower] : 0 < Δ) a
  have hp : 0 < ∏ j, b j := Finset.prod_pos fun j _ => hb.pos j
  let C := price Δ ^ a.length / ∏ j, b j
  refine ⟨max ‖basis G Δ a‖ C, fun m => ?_⟩
  cases m with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using
      le_max_left ‖basis G Δ a‖ C
  | succ m =>
    let v := ((step hz i)^[m+1]) a
    obtain ⟨hv, d, hd, he⟩ := iter_control h.lower hz i a hb (m+1)
    have hs : ∀ j, radius (v.point j) ≤ 1/2 := by
      unfold v
      rw [Function.iterate_succ_apply']
      exact small_step hz i _
    have hu := norm_bound hν hS h hG hc v hd hs
    change v.length = a.length + (m+1) at hv
    rw [he, hv, pow_add] at hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ C)
      (pow_nonneg (price_pos Δ).le _))
    unfold C
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
    exact hu


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
