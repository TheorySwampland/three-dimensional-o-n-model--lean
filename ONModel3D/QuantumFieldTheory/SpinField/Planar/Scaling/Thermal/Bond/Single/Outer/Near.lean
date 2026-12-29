module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Tangent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Exterior bounds at the true sphere descend to a slightly smaller sphere by strong continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B : ℝ} {v w : Magnetic Q} {F : Test}

variable {Δ : ℝ} {X : Pulse} {hQ : HasProducts Q} (hs : Scales Q Δ)

theorem enlarge (Δ : ℝ) (s : Spacing) {t : ℝ} (hr : t ≤ s.val * r) (hF : Outside r F) :
    Outside t (resize Δ s F) := by
  intro ω η he
  apply hF (field Δ s ω) (field Δ s η)
  intro g hg
  change s.val ^ (Δ-3) * ω (Dilation.pull (reciprocalScale s) g) =
    s.val ^ (Δ-3) * η (Dilation.pull (reciprocalScale s) g)
  apply congrArg (s.val ^ (Δ-3) * ·)
  apply he
  intro x hx
  change g (s.val⁻¹ • x) = 0
  apply hg
  have hf : radius (s.val⁻¹ • x) = s.val⁻¹ * radius x :=
    Stress.Geometry.radius_smul (inv_pos.mpr s.property).le x
  rw [hf,inv_mul_le_iff₀ s.property]
  exact hx.trans hr

theorem retreat (s : Spacing) (h : Tested v (1/4) B) :
    Tested (action hs (reciprocalScale s) v) ((1/4)/s.val) B := by
  intro Y hY
  have hh := h _ (enlarge Δ s (le_of_eq (mul_div_cancel₀ _ s.property.ne').symm) hY)
  rw [← action_probe hs,LinearIsometry.norm_map] at hh
  rw [← (action hs (reciprocalScale s)).inner_map_map,action_probe,action_probe,← resize_mul,
    show Dilation.mesh s (reciprocalScale s) = ⟨1,one_pos⟩ from
      Subtype.ext (mul_inv_cancel₀ s.property.ne'),resize_one] at hh
  exact hh

theorem at_pulse (X : Pulse) (hQ : HasProducts Q) {s : ℕ → Spacing}
    (hle : ∀ i, 1 ≤ (s i).val) (ht : Tendsto (fun i => (s i).val) atTop (𝓝 1)) :
    Tendsto (fun i => action hs (reciprocalScale (s i)) (X.value hQ)) atTop (𝓝 (X.value hQ)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨n,hn,_⟩ := X.cut hQ (show 0 < δ/3 by positivity)
  have hh := at_probe hs hle ht (X.trim n)
  filter_upwards [Metric.tendsto_nhds.mp hh (δ/3) (by positivity)] with i hi
  let L := action hs (reciprocalScale (s i))
  let w := probe Q (X.trim n)
  have he := dist_triangle4 (L (X.value hQ)) (L w) w (X.value hQ)
  rw [LinearIsometry.dist_map,dist_comm w (X.value hQ)] at he
  change dist (L w) w < δ/3 at hi
  have hx : dist (X.value hQ) w < δ/3 := by rw [dist_eq_norm]; exact hn
  exact he.trans_lt (by linarith only [hx,hi])

include hs in
theorem near (hB : ‖predict (1/4) (X.value hQ)‖ < B) :
    ∃ r : ℝ, 1/8 < r ∧ r < 1/4 ∧ Tested (X.value hQ) r B := by
  let s : ℕ → Spacing := fun i => ⟨1+1/((i:ℝ)+1),show (0:ℝ) < _ by positivity⟩
  have hs' (i : ℕ) : 1 < (s i).val := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto (fun i => (s i).val) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  let b := ‖predict (1/4) (X.value hQ)‖
  have hh := at_pulse hs X hQ (fun i => (hs' i).le) ht
  obtain ⟨i,hi,hj⟩ := ((ht.eventually_lt_const one_lt_two).and
    (Metric.tendsto_nhds.mp hh (B-b) (sub_pos.mpr hB))).exists
  refine ⟨(1/4)/(s i).val,(lt_div_iff₀ (s i).property).mpr ?_,
    (div_lt_iff₀ (s i).property).mpr ?_,?_⟩
  · linarith only [hi]
  · linarith only [hs' i]
  have hu : Tested (X.value hQ) (1/4) b :=
    Tested.of_outer le_rfl fun _ hY => (inner (mem hY)).symm
  rw [dist_eq_norm] at hj
  have hb := (retreat hs (s i) hu).close hj.le
  rwa [show b + (B-b) = B by ring] at hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
