module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Leg
import Mathlib.Tactic.Linarith

/-! Match both arms of the triple to the same short increment.
All comparisons occur at the same value of the chart parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set Filter MeasureTheory
open Latitude (belt widths)
open Loop (patch)

theorem pole_allowed : Allowed (fun _ => 0) :=
  fun _ _ => mem_insert_of_mem _ ⟨le_rfl,by norm_num⟩

theorem Requires.arm {p : ℝ → ℝ} (hp : Allowed p) (φ : ℝ) :
    Requires (fun t => Seen t (fun z => Bow.arm z (p z.1) φ)) :=
  Requires.seen fun _ hz => (cap_circles hz (hp _ hz.1) φ).frontier_union
    (cap_circles hz (pole_allowed _ hz.1) 0)

theorem Requires.leg {p : ℝ → ℝ} (hp : ∀ θ ∈ belt, p θ ∈ Icc 0 (1/100)) (φ : ℝ) :
    Requires fun t => ∀ F : Readout, Congruence.Leg F t →
      Same (fun z => F z (Bow.arm z (p z.1) φ)) (fun z => F z (join z (p z.1/2) π 0)) := by
  have ha : Allowed p := fun _ ht => mem_insert_of_mem _ (hp _ ht)
  have hb : Allowed (fun θ => p θ/2) := fun θ ht => mem_insert_of_mem _
    ⟨by linarith only [(hp θ ht).1],by linarith only [(hp θ ht).2]⟩
  refine ((Requires.arm ha φ).and (Requires.pair hb π 0)).mono fun _ h F hF θ ht => ?_
  filter_upwards [hF (φ := φ) ht (hp θ ht)] with r hh hr
  exact hh hr (h.1 _ ⟨ht,hr⟩) (h.2 _ ⟨ht,hr⟩)

def link (F : Readout) (h : ℝ) (j : ℕ) (z : ℝ × ℝ) :=
  bridge (F z) z (span z.1 h (j+1))

def hinge (F : Readout) (h : ℝ) (j : ℕ) (z : ℝ × ℝ) :=
  defect (F z) (arm z (span z.1 h (j+1)) π) (arm z (span z.1 h (j+1)) 0)

theorem Requires.double {h : ℝ} (hh : h ∈ Ioc (0:ℝ) (1/1000)) (j : ℕ) :
    Requires fun t => ∀ F : Readout, Congruence.Law F t → Congruence.Leg F t →
      Same (fun z => straightAt F h j z - 2*straightAt F h (j+1) z)
        (fun z => link F h j z - hinge F h j z) := by
  let p (θ : ℝ) := span θ h (j+1)
  have hp (θ : ℝ) (ht : θ ∈ belt) : p θ ∈ Icc 0 (1/100) := by
    unfold p
    rw [span_half]
    exact small_half hh j ht
  have ha : Allowed p := fun _ ht => mem_insert_of_mem _ (hp _ ht)
  have hb : Allowed (fun θ => p θ/2) := fun _ ht =>
    mem_insert_of_mem _ (small_half hh (j+1) ht)
  refine (((Requires.leg hp π).and (Requires.leg hp 0)).and
      ((Requires.equal_caps ha pole_allowed π 0).and
        (Requires.equal_caps hb pole_allowed π 0))).mono fun _ hr F hc hl θ ht => ?_
  filter_upwards [hr.1.1 F hl θ ht,hr.1.2 F hl θ ht,hr.2.1 F hc θ ht,hr.2.2 F hc θ ht]
    with r h₁ h₂ h₃ h₄ hw
  change rise (F (θ,r)) (θ,r) (span θ h j/2) π 0 - _ = _
  rw [← span_half]
  exact twice (F := F (θ,r)) (z := (θ,r)) ⟨ht,hw⟩ (hp θ ht)
    (h₁ hw) (h₂ hw) (h₃ hw) (h₄ hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
