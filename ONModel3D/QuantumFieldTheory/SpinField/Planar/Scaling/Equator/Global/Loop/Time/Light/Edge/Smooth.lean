module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A uniform angular smoothness estimate after a true transfer step -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open CenterPlane

variable (hν : IsFreeBoundaryState betaChi ν) {i : Bit}

theorem translated_mem (x : Whole ν) :
    timeTranslate hν 2 x.val ∈
      lpMeas ℂ ℂ (observed 2 (Stiffness.Markov.level 0 2)) 2 ν.toMeasure := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := Thermal.Bond.shift_preserves hν (Pi.single 0 2)
  have hm : Measurable[observed 2 (Stiffness.Markov.level 0 2)]
      (g ∘ shift (Pi.single 0 2)) := by
    apply measurable_observed ((hg.measurable.mono Recovery.Plane.face_le le_rfl).comp hp.measurable)
    intro σ τ h
    apply dependsOn_of_observed hg.measurable
    intro j hj
    apply h
    change j 0 = 0 at hj
    change ((Pi.single 0 2 : Site) + j) 0 = 2
    simp [hj]
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (timeTranslate_ae hν 2 x.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

theorem read_step (p : Index) (x : Whole ν) :
    restrict ν p (step hν x) = readPlane ν p (timeTranslate hν 2 x.val) := by
  have h := Plane.level hν x 1
  norm_num at h
  rw [h]
  rfl

private theorem swap_of_coord {u : Finset Bit} (hi : i ∈ u)
    (x y : EuclideanSpace ℂ (Row u)) {b : ℝ} (hy : ‖y‖ ≤ b)
    (hc : ∀ q, ‖x (flip hi q) - x q‖ ≤ (cost i ^ 3-1) *
      (‖y (flip hi q)‖ + 2*‖y q‖)) :
    ‖swap hi x - x‖ ≤ toll i * b := by
  have hx : ‖swap hi y‖ ≤ b := ((swap hi).le_opNorm y).trans
    ((mul_le_of_le_one_left (norm_nonneg y) (swap_norm hi)).trans hy)
  have hp : 0 ≤ cost i ^ 3 - 1 := sub_nonneg.mpr (one_le_pow₀ (cost_ge i))
  exact of_coord_bound (swap hi x - x) (swap hi y) y hp hc hx hy

include hν in
theorem swap_read (p : Index) (hi : i ∈ Patch.total p)
    {f : Lp ℂ 2 ν.toMeasure} (hf : f ∈ lpMeas ℂ ℂ
      (observed 2 (Stiffness.Markov.level 0 2)) 2 ν.toMeasure) :
    ‖swap hi (readPlane ν p f) - readPlane ν p f‖ ≤ toll i * ‖f‖ := by
  exact swap_of_coord hi (readPlane ν p f) (readPlane ν p (amplitude f))
    ((readPlane_bound p (amplitude f)).trans (amplitude_bound f))
    (fun q => coord_compare hν p hi q hf)

theorem swap_step (p : Index) (hi : i ∈ Patch.total p) (x : Whole ν) :
    ‖swap hi (restrict ν p (step hν x)) - restrict ν p (step hν x)‖ ≤ toll i * ‖x‖ := by
  rw [read_step]
  have h := swap_read hν p hi (translated_mem hν x)
  rw [(timeTranslate hν 2).norm_map] at h
  exact h

theorem average_step (p : Index) (hi : i ∈ Patch.total p) (x : Whole ν) :
    ‖average hi (restrict ν p (step hν x)) - restrict ν p (step hν x)‖ ≤ toll i * ‖x‖ := by
  have he (v : Wave.Layer p) :
      average hi v - v = (1/2:ℂ) • (swap hi v - v) := by
    ext q
    simp only [PiLp.sub_apply,average_apply,PiLp.smul_apply,swap_apply,smul_eq_mul]
    ring
  rw [he,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1/2:ℂ)‖ ≤ 1)).trans
    (swap_step hν p hi x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
