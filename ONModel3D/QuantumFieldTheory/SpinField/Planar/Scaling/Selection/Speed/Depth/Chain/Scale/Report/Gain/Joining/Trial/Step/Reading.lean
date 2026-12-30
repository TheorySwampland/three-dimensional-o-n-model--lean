module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Domination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Trim

/-! The truncated self and right readings predict the same local potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ] {R' R : ℕ}

/-- Phase average of one truncated reading on the left. -/
def Joint.readLeft (J : Joint Ω Θ U V R' R) (T : Θ → Pairing V Ω R)
    (B : ℝ) (i : Site) (y z : Word V (8*R)) : ℝ :=
  J.θ.mean fun t => (T t y z).left (trim B ∘ J.A t i)

/-- Phase average of one truncated reading on the right. -/
def Joint.readRight (J : Joint Ω Θ U V R' R) (T : Θ → Pairing V Ω R)
    (B : ℝ) (i : Site) (y z : Word V (8*R)) : ℝ :=
  J.θ.mean fun t => (T t y z).right (trim B ∘ J.A t i)

namespace Stage

variable [Nonempty U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] {L' L M' M : ℕ}
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R} {p : Letters U} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {D B : ℝ} {i : Site}
    (s : Stage J T p F q G L' L M' M a C ε H E)
    (hξ : Admissible q (M*L^4) (2*R) (3*R+2*L) D ξ)

include s

theorem posterior_error (hB : 0 < B) (hi : i ∈ box (3*R+2*L)) :
    ∑ y, entries q (box (8*R)) y *
      |J.θ.mean (fun t => J.posterior q y (trim B ∘ J.A t i)) - (a + Joint.target G L i y)| ≤
    C/B + ε := by
  refine mean_triangle (fun y => (s.positive _ y).le) ?_ (s.projected.projection i hi)
  refine phase_gap J.θ _ (fun y => (s.positive _ y).le)
    (fun t y => J.posterior q y (trim B ∘ J.A t i)) (fun t y => J.posterior q y (J.A t i)) ?_
  intro t
  exact (J.posterior_contraction s.positive _ _).trans (trim_moment hB (s.projected.moment i hi t))

theorem self_error (hB : 0 < B) (hi : i ∈ box (3*R+2*L)) :
    ∑ y, entries q (box (8*R)) y * |J.readLeft T B i y y - (a + Joint.target G L i y)| ≤
      B*E + (C/B + ε) := by
  refine mean_triangle (fun y => (s.positive _ y).le) ?_ (s.posterior_error hB hi)
  exact phase_gap J.θ _ (fun y => (s.positive _ y).le)
    (fun t y => (T t y y).left (trim B ∘ J.A t i))
    (fun t y => J.posterior q y (trim B ∘ J.A t i))
    (fun t => s.draw.self t _ hB.le _ fun _ => trim_bound hB.le _)

include hξ

theorem right_error (hD : 0 ≤ D) (hB : 0 < B) (hi : i ∈ box (3*R+2*L)) :
    payment ξ (fun y z => |J.readRight T B i y z - (a + Joint.target G L i z)|) ≤ D * (C/B + ε) := by
  let f := fun z => |J.θ.mean (fun t => J.posterior q z (trim B ∘ J.A t i)) -
    (a + Joint.target G L i z)|
  refine le_trans ?_ ((hξ.right (F := f) (fun _ => abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (s.posterior_error hB hi) hD))
  refine payment_mono hξ.nonneg fun y z hy => ?_
  simp only [Joint.readRight,s.draw.right _ y z (hξ.outer y z hy),f,le_refl]

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
