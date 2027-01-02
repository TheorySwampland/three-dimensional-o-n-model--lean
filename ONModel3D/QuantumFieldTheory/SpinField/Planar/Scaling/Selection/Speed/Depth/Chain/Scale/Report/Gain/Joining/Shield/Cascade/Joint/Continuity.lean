module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import NonzeroQFT.EuclideanTranslationTest

/-! A translated magnetic window is jointly continuous in the field and displacement. On a compact set of displacements all translated tests form one bounded set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_schwartz_shift)

private theorem real_shift (f : RealTest) :
    Continuous (fun x : Point 2 => f.compSubConstCLM ℝ x) := by
  let g := SchwartzMap.postcompCLM Complex.ofRealCLM f
  let R : SchwartzMap (Point 2) ℂ →L[ℝ] RealTest := SchwartzMap.postcompCLM Complex.reCLM
  exact (R.continuous.comp (continuous_schwartz_shift g)).congr fun _ =>
    SchwartzMap.ext fun _ => rfl

private theorem spin_shift (f : SpinTest 2) :
    Continuous (fun x : Point 2 => f.compSubConstCLM ℝ x) := by
  have hc (i : Fin 2) :
      Continuous (fun x : Point 2 =>
        componentTest (N := 2) i ((projectTest (N := 2) i f).compSubConstCLM ℝ x)) := by
    let L : RealTest →L[ℝ] SpinTest 2 := SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
    exact L.continuous.comp (real_shift _)
  exact (continuous_finsetSum Finset.univ fun i _ => hc i).congr fun x =>
    sum_component_project (f.compSubConstCLM ℝ x)

theorem test_move (f : SpinTest 2) :
    Continuous (fun q : Φ × Point 2 => Annulus.move q.2 q.1 f) := by
  let g (x : Point 2) := f.compSubConstCLM ℝ x
  have hg : Continuous g := spin_shift _
  refine continuous_iff_continuousAt.mpr fun u => ?_
  obtain ⟨K,hk,hK⟩ := exists_compact_mem_nhds u.2
  have hb := (hk.image hg).isVonNBounded ℝ
  have hs : Tendsto (fun q : Φ × Point 2 => q.1 - u.1) (𝓝 u) (𝓝 0) := by
    simpa only [sub_self] using (continuous_fst.tendsto u).sub_const u.1
  have ht : Tendsto (fun q : Φ × Point 2 => (q.1 - u.1) (g q.2)) (𝓝 u) (𝓝 0) := by
    refine tendsto_def.mpr fun V hv => ?_
    filter_upwards [hs.eventually (ContinuousLinearMap.eventually_nhds_zero_mapsTo hb hv),
      (continuous_snd.tendsto u).eventually_mem hK] with q hq h
    exact hq (Set.mem_image_of_mem _ h)
  have hm := ht.add ((u.1.continuous.comp (hg.comp continuous_snd)).tendsto u)
  change Tendsto (fun q : Φ × Point 2 => q.1 (g q.2)) (𝓝 u) (𝓝 (u.1 (g u.2)))
  simpa only [Function.comp_apply,_root_.sub_apply,
    sub_add_cancel,zero_add] using hm

theorem cylinder_move (hy : Exterior.Cylinder U Y) :
    Continuous (fun q : Φ × Point 2 => Y (Annulus.move q.2 q.1)) := by
  obtain ⟨s,P,rfl⟩ := hy
  exact P.continuous.comp (continuous_pi fun i => test_move i.val.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
