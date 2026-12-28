module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Reading

/-! The order of the two arm secants gives a modulus centered at
one fixed length. This upgrades the limiting readings to variable
positive lengths and joint continuity in the length and field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

open Critical NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {F : Finset Sweep.Site → ℝ} {b v w : ℝ} {u t : ℕ → ℝ}
    {P : FieldLaw 2} {f : ℝ → FieldLaw 2 → ℝ}

def Table (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (F : Finset Sweep.Site → ℝ) (f : ℝ → FieldLaw 2 → ℝ) : Prop :=
  ∀ v > 0, StripReading (probe ν S p) (clusterLaws ν S p) (Tube.arm F v) (f v)

theorem variation (hs : StripEntropy F b) (s : ℝ) (hv : 0 < v) (hw : 0 < w) :
    dist (Tube.arm F w s) (Tube.arm F v s) ≤ dist w v * (Tube.arm F v s / v) := by
  have hz : Tube.arm F 0 s = 0 := by simp [Tube.arm]
  have hm := Tube.arm_mono hs s
  have ho := OrderedArm.of_concave (e := fun v => Tube.arm F v s) hz hm (Tube.arm_concave hs s)
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total w v with hu|hu
  · have h := (le_div_iff₀' hw).mp (ho.secant hw hv hu)
    rw [abs_of_nonpos (sub_nonpos.mpr (hm hw.le hv.le hu)),abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith only [h,mul_div_cancel₀ (Tube.arm F v s) hv.ne']
  have h := (div_le_iff₀' hw).mp (ho.secant hv hw hu)
  rw [abs_of_nonneg (sub_nonneg.mpr (hm hv.le hw.le hu)),abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith only [h,mul_div_cancel₀ (Tube.arm F v s) hv.ne']

theorem Table.moving (hf : Table ν S p F f) (hs : StripEntropy F b)
    (ht : Tendsto t atTop atTop) (hy : Tendsto (probe ν S p ∘ t) atTop (𝓝 P))
    (hu : Tendsto u atTop (𝓝 v)) (hv : 0 < v) :
    Tendsto (fun i => Tube.arm F (u i) (t i)) atTop (𝓝 (f v P)) := by
  have hk : P ∈ clusterLaws ν S p :=
    ⟨Selection.Speed.spacing ∘ t,tendsto_exp_neg_atTop_nhds_zero.comp ht,hy⟩
  have hl := hf v hv P hk t ht hy
  have hb := (tendsto_iff_dist_tendsto_zero.mp hu).mul (hl.div_const v)
  rw [zero_mul] at hb
  have hd := hb.add (tendsto_iff_dist_tendsto_zero.mp hl)
  rw [zero_add] at hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd
  filter_upwards [hu.eventually_const_lt hv] with i hi
  exact (dist_triangle _ (Tube.arm F v (t i)) _).trans
    (add_le_add (variation hs _ hv hi) le_rfl)

theorem Table.continuous (hf : Table ν S p F f) (hs : StripEntropy F b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ContinuousOn (fun x : Spacing × FieldLaw 2 => f x.1.val x.2)
      (univ ×ˢ clusterLaws ν S p) := by
  refine Orbit.continuousOn_of_moving hν hS hp (F := fun a => f a.val)
    (fun v a => Tube.arm F v.val (-log a.val)) ?_
  intro a u r P ha hy hu
  apply hf.moving hs (Selection.Speed.tendsto_neg_log ha) _ (tendsto_subtype_rng.mp hu) r.property
  simpa only [Function.comp_def,probe,Selection.Speed.spacing_neg_log] using hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm
end
