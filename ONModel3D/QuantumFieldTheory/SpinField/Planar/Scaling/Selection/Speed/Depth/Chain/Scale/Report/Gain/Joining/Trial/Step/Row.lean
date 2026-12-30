module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Marginal

/-! Control each fine row by testing against words exceeding their density allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {p : Letters U} {l N : ℕ} {i : Site}

theorem read_mass (hh : Homogeneous p)
    (hw : StatisticalMechanics.move i (box l) ⊆ box N) (g : Word U l → ℝ) :
    (∑ u, entries p (box N) u * g (slice i l u)) = ∑ v, entries p (box l) v * g v := by
  rw [← sum_fiberwise univ (slice i l) (fun u : Word U N => entries p (box N) u * g (slice i l u))]
  refine sum_congr rfl fun v _ => ?_
  rw [← slice_mass hh hw v,sum_mul]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]

namespace Stage

variable {Ω Θ V : Type} [Fintype Ω] [Fintype Θ]
    [Nonempty V] [Fintype V] [MeasurableSpace V] {R' R L' L M' M : ℕ}
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {D B : ℝ}
    (s : Stage J T p F q G L' L M' M a C ε H E)
    (hξ : Admissible q (M*L^4) (2*R) (3*R+2*L) D ξ)

variable [MeasurableSingletonClass V]

include s hξ

theorem row_adjust (hD : 0 ≤ D) (hi : i ∈ box (3*R'+2*L'))
    (g : Word U (M'*L'^4) → ℝ) (hg : ∀ u, 0 ≤ g u) (hg' : ∀ u, g u ≤ 1) :
    ∑ u, marginal J.θ T ξ (slice i (M'*L'^4) ∘ J.X) u * g u ≤
      (∑ u, D * entries p (box (M'*L'^4)) u * g u) + D*E := by
  rw [marginal_sum]
  have he := s.left_word hξ hD hi g hg hg'
  rw [read_mass s.fine (s.window' hi),mul_add,mul_sum] at he
  simpa only [Function.comp_apply,mul_assoc] using he

theorem alarm_bound (hD : 0 ≤ D) (hi : i ∈ box (3*R'+2*L')) :
    cost J.θ T ξ (fun _ x _ =>
      let f := slice i (M'*L'^4) ∘ J.X
      alarm (marginal J.θ T ξ f (f x)) (D * entries p (box (M'*L'^4)) (f x))) ≤ 2*(D*E) := by
  have he := alarm_cost _ _ (s.row_adjust hξ hD hi)
  rwa [marginal_sum] at he

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
