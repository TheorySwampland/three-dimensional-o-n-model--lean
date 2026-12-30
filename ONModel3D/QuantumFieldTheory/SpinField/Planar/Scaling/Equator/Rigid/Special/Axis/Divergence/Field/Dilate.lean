module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Width
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The value at the dilated law is the eighth power of the scale times the
squared norm of the divergence vector at that time. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Pair.Physical (value slope)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Speed (spacing)
open Displacement (InBox)
open Equator.Orbit (timeAct)
open scoped Topology

/-- The mesh at a multiple of the scale gives the dilated law. -/
theorem dilated_mesh {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q)) (v : ℝ) :
    Tendsto (fun i => law ν S (probeUnit ν S p) (mesh ⌊Real.exp v*n i⌋₊)) atTop (𝓝 (timeAct p v Q)) := by
  let m i := ⌊Real.exp v*n i⌋₊
  have hc := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp (hc.const_mul_atTop (Real.exp_pos v))
  have hr : Tendsto (fun i => (m i:ℝ)/n i) atTop (𝓝 (Real.exp v)) :=
    (tendsto_nat_floor_mul_div_atTop (Real.exp_pos v).le).comp hc
  have hsp {k : ℕ} (hk : 0 < k) : spacing (Real.log k) = mesh k := by
    apply Subtype.ext
    rw [mesh_val hk]
    simp [spacing,Real.exp_neg,Real.exp_log (by positivity : 0 < (k:ℝ))]
  have ht : Tendsto (fun i => Real.log (n i)) atTop atTop := Real.tendsto_log_atTop.comp hc
  have hu : Tendsto (fun i => Real.log (m i) - Real.log (n i)) atTop (𝓝 v) := by
    have h := hr.log (Real.exp_pos v).ne'
    rw [Real.log_exp] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0),hm.eventually (eventually_gt_atTop 0)] with i h₁ h₂
    rw [Real.log_div (by positivity) (by positivity)]
  have h₁ : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (Real.log (n i)))) atTop (𝓝 Q) := by
    refine hl.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [hsp hi]
  refine (Orbit.tendsto_timeAct hν hS hp ht h₁ hu).congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
  rw [add_sub_cancel,hsp hi]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ} {C γ c H b α κ : ℝ}

/-- The value of the lattice divergence at the dilated law. -/
theorem value_dilation (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hg : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hq : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b) (j : Fin 3) (v : ℝ) :
    value W Y k hk A j (timeAct p v Q) = Real.exp (8*v) *
      ‖divergence (stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A) (Pi.single 0 (Real.exp v))
        (Pi.single (Equiv.swap 0 2 j) 1)‖^2 := by
  let ρ := Real.exp v
  have hρ : 0 < ρ := Real.exp_pos v
  let m i := ⌊ρ*n i⌋₊
  let ℓ := ‖divergence (stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A) (Pi.single 0 ρ)
    (Pi.single (Equiv.swap 0 2 j) 1)‖
  have hc := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn'
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp (hc.const_mul_atTop hρ)
  obtain ⟨L,hs,hL⟩ := Pair.Physical.mesh_limit hν hg hA hq hU hr hS hp hm (dilated_mesh hν hS hp hn' hl' v) j
  have hv : value W Y k hk A j (timeAct p v Q) = L^2 := (hs.pow 2).limUnder_eq
  let X i := Displacement.divergence (finest W ν Y k A α κ (m i)) j
  let Z i := Displacement.divergence (finest W ν Y k A α κ (n i)) j
  have h₁ := level_limit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg hA hq hU hr hρ j
  have h₂ := (finest_shift (W := W) (Y := Y) hν hg hA hq hU hr hρ j).comp hn'
  have hscale := tendsto_nhdsWithin_iff.mpr
    ⟨(reportScale_bound hq.alpha hq.kappa).tendsto_zero,
      (Eventually.of_forall fun n => reportScale_pos α κ n : ∀ᶠ n in atTop,
        reportScale α κ n ∈ Set.Ioi (0:ℝ))⟩
  have hbox : ∀ᶠ i in atTop, InBox ν (m i) (X i) ∧ InBox ν (m i) (Z i) := by
    filter_upwards [(hscale.comp hm).eventually (Pair.Width.local_width (W := W) (Y := Y) hν hg hA one_pos),
      (hscale.comp hn').eventually (Pair.Width.local_width (W := W) (Y := Y) hν hg hA hρ),
      hm.eventually (hq.length.eventually_ge_atTop 8),hn'.eventually (hq.length.eventually_ge_atTop 8)]
      with i c₁ c₂ c₃ c₄
    have d₁ := c₁ (m i) c₃ j
    rw [one_mul,Nat.floor_natCast] at d₁
    refine ⟨?_,?_⟩
    · change InBox ν (m i) (Displacement.divergence (finest W ν Y k A α κ (m i)) j)
      rw [finest,reading_width]
      exact d₁
    · change InBox ν (m i) (Displacement.divergence (finest W ν Y k A α κ (n i)) j)
      rw [finest,reading_width]
      exact c₂ (n i) c₄ j
  have h₃ : Tendsto (fun i => (n i:ℝ)^4 * Shell.mirror ν (X i) (m i)) atTop (𝓝 ℓ) := by
    have hd : Tendsto (fun i => (n i:ℝ)^4 * Shell.mirror ν (X i) (m i) -
        (n i:ℝ)^4 * Shell.mirror ν (Z i) (m i)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h₂
      filter_upwards [hbox] with i hi
      have h := Pair.Physical.mirror_gap (n := n i) hν (hi.1.sub hi.2) hi.2
      rw [Real.norm_eq_abs]
      refine h.trans_eq ?_
      rw [Function.comp_apply,divergence_sub]
    have h := hd.add h₁
    rw [zero_add] at h
    exact h.congr fun i => sub_add_cancel _ _
  have h₄ : Tendsto (fun i => ((m i:ℝ)/n i)^4 * ((n i:ℝ)^4 * Shell.mirror ν (X i) (m i))) atTop (𝓝 (ρ^4*ℓ)) :=
    (((tendsto_nat_floor_mul_div_atTop hρ.le).comp hc).pow 4).mul h₃
  have h₅ : L = ρ^4*ℓ := by
    refine tendsto_nhds_unique hL (h₄.congr' ?_)
    filter_upwards [hn'.eventually (eventually_gt_atTop 0)] with i hi
    have hi' : (n i:ℝ) ≠ 0 := by positivity
    rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hi']
    rfl
  rw [hv,h₅,mul_pow,← pow_mul]
  congr 1
  rw [← Real.exp_natCast_mul]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
