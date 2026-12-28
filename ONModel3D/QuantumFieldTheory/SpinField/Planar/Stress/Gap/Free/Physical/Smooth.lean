module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Vector

/-!
# Smooth Hilbert-valued magnetic vectors

The reflected kernel is analytic away from collisions. Smoothness
of its scalar entries gives differentiability to every order in the
completed space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

theorem smooth_join {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → Config 2 k} {g : U → Config 2 m} {u : U}
    (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u) :
    ContDiffAt ℝ ∞ (fun t => Fin.append (f t) (flip ∘ g t)) u := by
  refine contDiffAt_pi.mpr fun i => ?_
  cases i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact contDiffAt_pi.mp hf j
  | right j =>
    simp only [Fin.append_right,Function.comp_apply]
    exact smooth_flip.contDiffAt.comp _ (contDiffAt_pi.mp hg j)

def positions (v : Point 2) : Config 2 2 := ![0,center v]

theorem smooth_positions (hv : Good v) : ContDiffAt ℝ ∞ positions v := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiffAt_const
  exact smooth_center (inner_pole hv)

theorem smooth_inner (c : Fin 2) (x y : P.carrier) (hv : Good v) (hw : Good w) :
    ContDiffAt ℝ ∞ (fun t : Point 2 × Point 2 =>
      ⟪raw F c x t.1, raw F c y t.2⟫_ℝ) (v,w) := by
  let r := pairRow F c x hv
  let s := pairRow F c y hw
  have hh := (F.joint.analytic (Fin.append r.letter (F.mirror ∘ s.letter))
    (joint r s)).contDiffAt (n := ∞)
  have hg := smooth_join ((smooth_positions hv).comp (v,w) contDiffAt_fst)
    ((smooth_positions hw).comp (v,w) contDiffAt_snd)
  have hf := ((smooth_scale Δ (inner_pole hv)).comp (v,w) contDiffAt_fst).mul
    (((smooth_scale Δ (inner_pole hw)).comp (v,w) contDiffAt_snd).mul (hh.comp (v,w) hg))
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [(Good.open_set.prod Good.open_set).mem_nhds (x := (v,w)) ⟨hv,hw⟩] with t ht
  rw [raw_good F c x ht.1,raw_good F c y ht.2,real_inner_smul_left,real_inner_smul_right,
    inner_vector]
  rfl

theorem smooth_raw (c : Fin 2) (x : P.carrier) (hv : Good v) :
    ContDiffAt ℝ ∞ (raw F c x) v :=
  Insertion.Radial.Gram.Smooth.contDiffAt (s := {u | Good u})
    ⟨Good.open_set,fun _ hu _ hw => smooth_inner F c x x hu hw⟩ hv

def sectionMap (c : Fin 2) : Section P.carrier (Hilbert F) :=
  ⟨raw F c,fun x _ => ⟨smooth_raw F c x,raw_bad F c x⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
