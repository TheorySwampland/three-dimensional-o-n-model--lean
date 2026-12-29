module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Region.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Invariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The diameter scale only enters the separated costs. The coefficient
of the straight test stays equal to the number of endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

open StatisticalMechanics
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q : ℝ}

theorem nonneg {S : Finset Sweep.Site → ℝ} (he : ExteriorMonotone S)
    (r w h : ℝ) : 0 ≤ G S r w h := by
  refine Arm.Buffer.nonneg he (Flat.window_bar ..) (Flat.window_bottom ..)
    ((Flat.window_top ..).sdiff (Flat.window_bar ..))
    (disjoint_left.mpr fun _ hx hy => hy.2 hx) ?_
  apply disjoint_left.mpr
  rintro z hz (hw|hu)
  · exact hw.2.1.not_gt hz.2
  exact (show 0 ≤ z.im from hu.1.2).not_gt hz.2

/-- Two open ends at scale s. The large region may extend to scale R. -/
theorem wide (hν : IsFreeBoundaryState betaChi ν) (hq : 0 < q) (hu : q ≤ 1/8000) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s R : ℝ, 0 < s → s ≤ R → ∀ {A C T : Set ℂ},
      Sweep.Window A → Sweep.Window C → Sweep.Window T → Nonempty (SlitWide q s R A C T) →
      charge (Plane.entropy ν) A C T ≤ D*(R/s)^2 +
        2*G (Plane.entropy ν) (ρ*s) (ρ*s/8) (q*(ρ*s)) := by
  obtain ⟨N,c,hN,hc,hcost⟩ := Region.estimate hq
  let M := Plane.entropy ν {0}
  let D := 3*c + 80000*|M| * N^2
  refine ⟨D,by unfold D; positivity,?_⟩
  intro s R hs hR A C T ha hC ht h
  obtain ⟨d⟩ := h
  rcases le_total N s with hNs|hsN
  · have hd := Pass.bound hν ha hC ht
      (d.left.window_lip q) (d.left.window_high q) d.left.window_low
      (d.right.window_lip q) (d.right.window_high q) d.right.window_low
      (c := c*(R/s)^2)
      (fun ω => d.pointwise ω hs hu ha hC ht (hcost s R hs hNs hR _ _ _))
    rw [d.left.price (Plane.translation hν),d.right.price (Plane.translation hν)] at hd
    refine hd.trans ?_
    have hm : 3*c ≤ D := le_add_of_nonneg_right (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (R/s))]
  have hR' := hs.trans_le hR
  have ha' := Area.charge_le (Plane.strip hν) ha hC ht d.o
    (show 0 < 100*R by positivity) (fun z hz => d.extent z (Or.inl (Or.inl hz)))
  refine ha'.trans (le_add_of_le_of_nonneg ?_
    (mul_nonneg zero_le_two (nonneg (Plane.box hν).exterior _ _ _)))
  have hm : 80000*|M| * s^2 ≤ D :=
    le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsN 2) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg (R/s)))
  change 8 * |M| * (100*R)^2 ≤ _
  apply le_of_eq
  field_simp
  ring

theorem slit (hν : IsFreeBoundaryState betaChi ν) (hq : 0 < q) (hu : q ≤ 1/8000) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {s : ℝ} {A C T : Set ℂ}, 0 < s →
      Sweep.Window A → Sweep.Window C → Sweep.Window T → SlitData q s A C T →
      charge (Plane.entropy ν) A C T ≤ D + 2*G (Plane.entropy ν) (ρ*s) (ρ*s/8) (q*(ρ*s)) := by
  obtain ⟨D,hD,hw⟩ := wide hν hq hu
  refine ⟨D,hD,?_⟩
  intro s A C T hs ha hc ht d
  simpa only [div_self hs.ne',one_pow,mul_one] using hw s s hs le_rfl ha hc ht ⟨d.wide⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
