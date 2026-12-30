module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Restart
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Fixed

/-! On the coupling at the terminal scale, every fixed restart has
the limit obtained by iterating the stationary channel. These limits
approach the word probability of the stationary reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint

open Critical Reference MeasureTheory Filter Stress NonGaussian
open Selection.Letter.Packet.Field (probability rebase factor factor_limit Radial.System)
open Selection.Letter.Packet.Field.Push (probability_abs measurable_probability)
open Meet.Restart (joint approach)
open Recovery.Plane (Realization)
open Recovery.Layer.Match (Sphere.sample)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Equator.Rigid (normalizedLaw axialUnit)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical

local notation "Ω" => SpinConfiguration 2
local notation "M" => Meet.Restart.mesh

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {S : LatticeFamily} {p : RealTest}
    {Δ : ℝ} {c : Spacing} {L m : ℕ} {j : ℕ → ℕ} {A : Type} [Fintype A]
    {U W : Reader A} {K : Channel (width m) A} {Ξ : Type} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}

def fixedWeight (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (Δ : ℝ) (L : ℕ)
    (K : Channel (width m) A) (U : Reader A) (V : Finset Site) (y : ↥V → A) (k n : ℕ) (σ : Ω) : ℝ :=
  probability ((Selection.Letter.Packet.Sensor.step Δ K)^[k] U) V y
    (factor ν Δ m k (Chain.radius m L (n-k)) •
      Recovery.Layer.Match.Sphere.sample ν S (Chain.radius m L n) σ)

theorem fixed_square (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ) (hc : (joint hν S p Q c).NeBot)
    (hm : 0 < m) (hj : Tendsto j atTop (axis ν S p Q m L)) (K : Channel (width m) A)
    (hU : FiniteReader U) (V : Finset Site) (y : ↥V → A)
    (h : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun n => field S (axialUnit hν) (M (Chain.radius m L (j n))))) (k : ℕ) :
    Square ρ (fun n => fixedWeight ν S Δ L K U V y k (j n) ∘ π n)
      (probability (rebase Q c ((Selection.Letter.Packet.Sensor.step Δ K)^[k] U)) V y ∘ G) := by
  have ht := on_axis hν hS hp hQ hc hm L
  have hu := ht.comp ((fixed_back hν hS hp hQ (Meet.Restart.scales s.covariance)
    (log_width hm) (Real.log (width L)) k).comp hj)
  have ha := (factor_limit hν hS hp hQ s.covariance hc m k).comp hu
  have hb := readerScale_limit hν hS hp hQ hc ((ht.comp hj).mono_right inf_le_left)
  have hh := ha.mul hb
  rw [one_mul] at hh
  have he := (hU.iterate Δ K k).square V y
    (fun n => (h.measurable n).comp (h.mesh n).measurable) h.field.measurable h.limit hh
  simp only [fixedWeight,Function.comp_def,readerScale_eq hν,smul_smul]
  exact he

theorem approach_square (s : Radial.System Q Δ) (hG : MeasurePreserving G ρ (normalizedLaw Q).toMeasure)
    {X : ℕ → Reader A} (h : Selection.Letter.Packet.Sensor.Approaches
      (Q.map fun ω => c.val • ω) X W) (V : Finset Site) (y : ↥V → A) :
    Square ρ (fun k => probability (rebase Q c (X k)) V y ∘ G)
      (probability (rebase Q c W) V y ∘ G) := by
  let Z (U : Reader A) := probability (rebase Q c U) V y ∘ G
  have hb (U : Reader A) (ξ : Ξ) : ‖Z U ξ‖ ≤ 1 := probability_abs _ _ _ _
  have hm (U : Reader A) : Measurable (Z U) := (measurable_probability _ _ _).comp hG.measurable
  have hi (U : Reader A) : MemLp (Z U) 2 ρ := MemLp.of_bound (hm U).aestronglyMeasurable 1
    (.of_forall (hb U))
  have hμ := Recovery.Layer.Match.Sphere.conformal_map s.covariance c.val
  have hp := (Selection.Letter.Packet.Field.Radial.normed_preserves c s.positive).comp hG
  have ht : ∀ᵐ ξ ∂ρ, Tendsto (fun k => Z (X k) ξ) atTop (𝓝 (Z W ξ)) := by
    filter_upwards [hp.quasiMeasurePreserving.ae
      (ae_all_iff.mpr fun i : ↥V => h.shift hμ i.val)] with ξ hξ
    exact tendsto_finsetProd _ fun i _ => hξ i (y i)
  refine ⟨hi W,fun k => hi _,?_⟩
  let E (k : ℕ) (ξ : Ξ) := (Z (X k) ξ - Z W ξ)^2
  have hE (k : ℕ) : Measurable (E k) := ((hm _).sub (hm _)).pow_const _
  have hbound (k : ℕ) (ξ : Ξ) : ‖E k ξ‖ ≤ ((1:ℝ)+1)^2 := by
    unfold E
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (hb _ _) (hb _ _))) _
  have hzero : ∀ᵐ ξ ∂ρ, Tendsto (fun k => E k ξ) atTop (𝓝 0) := by
    filter_upwards [ht] with ξ hξ
    simpa only [E,sub_self,zero_pow (by decide : 2 ≠ 0)] using
      ((hξ.sub (tendsto_const_nhds (x := Z W ξ))).pow 2)
  have hh := tendsto_integral_of_dominated_convergence (F := E) (f := fun _ => 0)
    (fun _ => ((1:ℝ)+1)^2) (fun k => (hE k).aestronglyMeasurable)
    (integrable_const _) (fun k => .of_forall (hbound k)) hzero
  rw [integral_zero] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint
end
