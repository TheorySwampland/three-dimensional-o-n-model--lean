module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Table
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rate
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Local observations on odd meshes bound the relative magnetic
unit from below and the fourth moment from above. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Filter MeasureTheory Critical NonGaussian
open Equator.Rigid (line)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Restart (approach along boxUnit joint)
open Recovery.Letter
open Uniqueness.Rank.Radial.Wall.Read (gain)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing}

theorem line_region (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {d : ℝ} (hd : d < line Q 1) :
    ∃ V : Set (FieldLaw 2), IsClosed V ∧ V ∈ 𝓝 Q ∧
      ∀ μ ∈ clusterLaws ν S p, μ ∈ V → d ≤ line μ 1 := by
  let K := clusterLaws ν S p
  let π (R : FieldLaw 2) := R.map (OrderedPhase.fieldCoordinates (N := 2))
  have hc : Continuous π :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective π := fun _ _ h =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure h)
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  let D : Set ↥K := {R | line R.val 1 ≤ d}
  have hline : Continuous (fun R : ↥K => line R.val 1) :=
    continuousOn_iff_continuous_domRestrict.mp (Equator.Rigid.continuousOn_line hν hS hp one_pos)
  have hD : IsClosed D := isClosed_le hline continuous_const
  let B := (π ∘ (Subtype.val : ↥K → FieldLaw 2)) '' D
  have hB : IsClosed B := (hD.isCompact.image (hc.comp continuous_subtypeVal)).isClosed
  have hπQ : π Q ∈ Bᶜ := by
    rintro ⟨R,hR,he⟩
    have hRQ : R.val = Q := hi he
    change line R.val 1 ≤ d at hR
    exact hd.not_ge (hRQ ▸ hR)
  obtain ⟨W,hW,hclosed,hWB⟩ :=
    exists_mem_nhds_isClosed_subset (hB.isOpen_compl.mem_nhds hπQ)
  refine ⟨π ⁻¹' W,hclosed.preimage hc,(hc.tendsto Q).eventually_mem hW,?_⟩
  intro μ hμ hWμ
  by_contra! hμbad
  exact hWB hWμ ⟨⟨μ,hμ⟩,hμbad.le,rfl⟩

theorem joint_on_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot) :
    HasFieldLimit (approach ν S p Q) (fun L => law ν S (boxUnit hν) (Meet.Restart.mesh L))
      (Q.map (fun ω => c.val • ω)) ∧
    Tendsto (fun L => Unit.factor hν S p (Meet.Restart.mesh L)) (approach ν S p Q) (𝓝 c.val) := by
  let _ : (approach ν S p Q).NeBot := Meet.Restart.approach_neBot hν hS hp hQ
  let _ : T2Space (FieldLaw 2) := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨d,hd⟩ := Unit.reference hν hS hp hQ
  have hw : Tendsto width (approach ν S p Q) atTop :=
    (tendsto_atTop_mono (fun i => show i ≤ width i by unfold width; omega)
      tendsto_id).mono_left inf_le_left
  have hraw : HasFieldLimit (approach ν S p Q)
      (fun L => law ν S (boxUnit hν) (Meet.Restart.mesh L)) (Q.map (fun ω => d.val • ω)) ∧
      Tendsto (fun L => Unit.factor hν S p (Meet.Restart.mesh L)) (approach ν S p Q) (𝓝 d.val) :=
    hd.on_mesh hν hS hp width_pos hw along
  have hc' : Tendsto (fun L => law ν S (boxUnit hν) (Meet.Restart.mesh L)) (approach ν S p Q)
      (𝓝 (Q.map (fun ω => c.val • ω))) := by
    rw [← joint_eq hν hS hp hQ hc]
    exact tendsto_comap.mono_left inf_le_right
  have he := tendsto_nhds_unique hraw.1.1 hc'
  have hcal : Unit.Reference (Q.map (fun ω => c.val • ω)) := he ▸ hd
  have hd' : d = c := Subtype.ext (Unit.Calibrates.unique hd.tests hcal.tests d.property.le c.property.le)
  subst d
  exact hraw

private def fourth (ψ : RealTest) (R : FieldLaw 2) : ℝ :=
  ∫ ω, (ω (componentTest 0 ψ))^4 ∂R.toMeasure

private theorem tendsto_fourth {l : Filter ℕ} {Y : ℕ → FieldLaw 2} {R : FieldLaw 2}
    (h : HasFieldLimit l Y R) (ψ : RealTest) :
    Tendsto (fun n => fourth ψ (Y n)) l (𝓝 (fourth ψ R)) := by
  simpa only [fourth,mixedMoment,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (h.2 4 (fun _ => componentTest 0 ψ)).2.2

theorem prices (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (hgain : 0 < gain Q) (ψ : RealTest) :
    ∃ (P : ℕ → Prop) (b M : ℝ), 0 < b ∧ 0 < M ∧ (∀ᶠ L in approach ν S p Q, P L) ∧
      ∀ μ ∈ clusterLaws ν S p, (∀ᶠ L in approach ν S p μ, P L) →
        ∀ c' : Spacing, (joint hν S p μ c').NeBot →
          b ≤ c'.val / gain μ ∧
            (∫ ω, (ω (componentTest 0 ψ))^4 ∂(μ.map (fun ω => c'.val • ω)).toMeasure) ≤ M := by
  let d := line Q 1 / 2
  have hQline : 0 < line Q 1 := Real.sqrt_pos.mp (inv_pos.mp hgain)
  have hd : 0 < d := div_pos hQline two_pos
  obtain ⟨V,hclosed,hV,hline⟩ := line_region hν hS hp (half_lt_self hQline)
  let A (L : ℕ) := Meet.Restart.mesh L
  let Y (L : ℕ) := law ν S (probeUnit ν S p) (A L)
  let Z (L : ℕ) := law ν S (boxUnit hν) (A L)
  let m₀ := fourth ψ (Q.map (fun ω => c.val • ω))
  let M := m₀ + 1
  let b := (c.val / 2) * Real.sqrt d
  let P (L : ℕ) := Y L ∈ V ∧ c.val / 2 ≤ Unit.factor hν S p (A L) ∧ fourth ψ (Z L) ≤ M
  have hm₀ : 0 ≤ m₀ := integral_nonneg fun _ => by positivity
  have hbase := joint_on_mesh hν hS hp hQ hc
  refine ⟨P,b,M,mul_pos (div_pos c.property two_pos) (Real.sqrt_pos.mpr hd),
    add_pos_of_nonneg_of_pos hm₀ zero_lt_one,?_,?_⟩
  · have hy : Tendsto Y (approach ν S p Q) (𝓝 Q) := along
    have hm : m₀ < M := lt_add_of_pos_right _ zero_lt_one
    exact (hy.eventually_mem hV).and
      (((hbase.2.eventually_const_lt (half_lt_self c.property)).mono fun _ h => h.le).and
        ((tendsto_fourth hbase.1 ψ).eventually_le_const hm))
  · intro μ hμ hP c' hc'
    let _ : (approach ν S p μ).NeBot := Meet.Restart.approach_neBot hν hS hp hμ
    have hy : Tendsto Y (approach ν S p μ) (𝓝 μ) := along
    have hμV : μ ∈ V := hclosed.mem_of_tendsto hy (hP.mono fun _ h => h.1)
    have ht := joint_on_mesh hν hS hp hμ hc'
    have hscale : c.val / 2 ≤ c'.val := ge_of_tendsto ht.2 (hP.mono fun _ h => h.2.1)
    refine ⟨?_,le_of_tendsto (tendsto_fourth ht.1 ψ) (hP.mono fun _ h => h.2.2)⟩
    rw [gain,div_inv_eq_mul]
    exact mul_le_mul hscale (Real.sqrt_le_sqrt (hline μ hμ hμV)) (Real.sqrt_nonneg _) c'.property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
end
