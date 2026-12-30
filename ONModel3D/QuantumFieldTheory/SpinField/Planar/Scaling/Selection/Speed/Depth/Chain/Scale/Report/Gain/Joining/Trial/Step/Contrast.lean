module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Reading
import Mathlib.Tactic.Ring

/-! Transport the integrated error in recovering the field contrast from the clipped readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

namespace Joint

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ] {R' R : ℕ}

/-- Difference of all clipped joint readings. -/
def contrast (J : Joint Ω Θ U V R' R) (L : ℕ) (B : ℝ) (t : Θ) (x w : Ω) : ℝ :=
  ∑ i ∈ box (3*R+2*L), (trim B (J.A t i x) - trim B (J.A t i w))

theorem run_contrast (J : Joint Ω Θ U V R' R) (T : Θ → Pairing V Ω R)
    (L : ℕ) (B : ℝ) (y z : Word V (8*R)) :
    run J.θ T (J.contrast L B) y z =
      ∑ i ∈ box (3*R+2*L), (J.readLeft T B i y z - J.readRight T B i y z) := by
  unfold contrast
  rw [run_sum J.θ T _ (fun i t x w => trim B (J.A t i x) - trim B (J.A t i w))]
  exact sum_congr rfl fun i _ => run_sub J.θ T (fun t x _ => trim B (J.A t i x))
    (fun t _ w => trim B (J.A t i w)) y z

end Joint

namespace Stage

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ]
    [Nonempty U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] {R' R L' L M' M : ℕ}
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R} {p : Letters U} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {D B : ℝ} {i : Site}
    (s : Stage J T p F q G L' L M' M a C ε H E)
    (hξ : Admissible q (M*L^4) (2*R) (3*R+2*L) D ξ)

variable [MeasurableSingletonClass V]

include s hξ

theorem left_error (hD : 0 ≤ D) (hB : 0 < B) (hi : i ∈ box (3*R+2*L)) :
    payment ξ (fun y z => |J.readLeft T B i y z - (a + Joint.target G L i y)|) ≤
      D * (B*E + (C/B + ε)) := by
  let f := fun y => |J.readLeft T B i y y - (a + Joint.target G L i y)|
  refine (s.local_test hξ _ f (fun _ => abs_nonneg _) ?_).trans
    (mul_le_mul_of_nonneg_left (s.self_error hB hi) hD)
  rcases s.aligned i hi with he | ⟨he,hs⟩
  · refine Or.inl ⟨i,hi,?_⟩
    intro y z hy v hv
    have hr : J.readLeft T B i y z = J.readLeft T B i v v :=
      congrArg J.θ.mean (funext fun t => he t y z hy v hv (trim B))
    have ht : Joint.target G L i y = Joint.target G L i v :=
      Thin.partial_congr G s.width (Reflect.Trial.slice_agree hv)
    rw [hr,ht]
  refine Or.inr ?_
  intro y z hy
  have hr : J.readLeft T B i y z = J.readLeft T B i z z :=
    congrArg J.θ.mean (funext fun t => he t y z hy (trim B))
  have ht : Joint.target G L i y = Joint.target G L i z :=
    Thin.partial_congr G le_rfl (Reflect.Trial.slice_agree (hs y z hy))
  rw [hr,ht]

theorem site_error (hD : 0 ≤ D) (hB : 0 < B) (hi : i ∈ box (3*R+2*L)) :
    payment ξ (fun y z => |(J.readLeft T B i y z - J.readRight T B i y z) -
      (Joint.target G L i y - Joint.target G L i z)|) ≤ D * (B*E + 2*(C/B+ε)) := by
  have he := add_le_add (s.left_error hξ hD hB hi) (s.right_error hξ hD hB hi)
  rw [← payment_add] at he
  refine le_trans ?_ (he.trans_eq (by ring))
  refine payment_mono hξ.nonneg fun y z _ => ?_
  rw [show (J.readLeft T B i y z - J.readRight T B i y z) -
      (Joint.target G L i y - Joint.target G L i z) =
      (J.readLeft T B i y z - (a + Joint.target G L i y)) -
      (J.readRight T B i y z - (a + Joint.target G L i z)) by ring]
  exact abs_sub _ _

/-- Integrated error in recovering the coarse field increment. -/
theorem contrast_error (hD : 0 ≤ D) (hB : 0 < B) :
    payment ξ (fun y z => |run J.θ T (J.contrast L B) y z -
      (windowField G (3*L) (3*R+2*L) y - windowField G (3*L) (3*R+2*L) z)|) ≤
    (box (3*R+2*L)).card * (D * (B*E + 2*(C/B+ε))) := by
  refine payment_sum_le hξ.nonneg _ (fun i y z =>
    |(J.readLeft T B i y z - J.readRight T B i y z) -
    (Joint.target G L i y - Joint.target G L i z)|) ?_ (fun i hi => s.site_error hξ hD hB hi)
  intro y z _
  rw [J.run_contrast,windowField,windowField,← sum_sub_distrib,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
