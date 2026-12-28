module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Fade

/-!
# An invisible tensor surrounding a single spin

The shell itself supplies the invisible insertion. The center and
all exterior spins form a single magnetic word in the translated
vanishing test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tower
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p t : ℝ}
    {n : ℕ → ℕ} {m k : ℕ} {ι : Type} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {κ : Fin 3 × Fin 3 → ι}
    {θ : ι → ι} {i : ι} {V : Point 2 → Point 2} {g : Point 2 → ℝ}
    {A : Point 2 → Tensor} {y : Config 2 m}


theorem vanishes (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hj : PointSource.Joint ν Y H)
    (hσ : ∀ a, (Y (σ a)).X = (PointSource.spin z n a).X)
    (hi : ∀ a, (Y (κ a)).Invisible ν (magneticTests z)) (c : Fin 2) (l : Fin m → Fin 2)
    (ht : 0 < t) (hy : Function.Injective y) (hfar : ∀ a, 4 * t < ‖y a‖) :
    Flux.result H (σ c) κ A k t (σ ∘ l) y = 0 := by
  have he : (Fin.cons (σ c) (σ ∘ l) : Fin (m+1) → ι) = σ ∘ Fin.cons c l := by
    funext j
    cases j using Fin.cases <;> simp
  unfold Flux.result
  rw [he]
  suffices (∫ u in Visitor.unitShell, ∑ a, ∑ b,
      A u a b / 2 * H (m+2) (Fin.cons (κ (a,b)) (σ ∘ Fin.cons c l))
        (Fin.cons (t • u) (Fin.cons 0 y))) = 0 by rw [this,mul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem Visitor.compact_unitShell.measurableSet] with u hu
  have hx := Flux.clear_center ht hy (fun a => by linarith [hfar a]) u hu
  rw [zero_add] at hx
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    mul_eq_zero_of_right _ (Charge.Fade.translated hν hn hj hσ (hi (a,b)) (Fin.cons c l) hx)

theorem fades_spin (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hj : PointSource.Joint ν Y H)
    (hσ : ∀ a, (Y (σ a)).X = (PointSource.spin z n a).X)
    (hi : ∀ a, (Y (κ a)).Invisible ν (magneticTests z)) (c : Fin 2)
    (hA : ContinuousOn A Visitor.unitShell) (k : ℕ) :
    Fades ν (magneticTests z) n (Flux.F Y (σ c) κ A k) := by
  refine Charge.Fade.ZeroAway.fades ?_ hν hS h hn
  intro t ht β hβ m l y hy hfar x hx
  let Y' := fun a => (Y a).along hβ
  have hσ' (a) : (Y' (σ a)).X = (PointSource.spin z (n ∘ β) a).X :=
    congrArg (fun f => f ∘ β) (hσ a)
  have hy' : Function.Injective y := (Fin.cons_injective_iff.mp hy).2
  have hh := Flux.single_limit (hn.comp hβ) (hj.along hβ) ht hA k
    (σ c) κ (σ ∘ l) (x := x) hx hy' hfar
  rw [vanishes hν hn hj hσ hi c l ht hy' hfar] at hh
  exact hh.congr fun j => Charge.Fade.product_pairing hσ' l (x j)
    (Flux.F Y' (σ c) κ A k t j) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive
end
