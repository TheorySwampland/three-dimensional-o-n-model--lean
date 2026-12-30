module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Corridor

/-! One stress column works for every pair and for all physical
locations. Vary either height by using the corresponding point as
the first letter of an experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (predictionComparison prediction_sub_le_of_integrable)
open Stress.Fixed.Construction.Displacement (inBox_bounded mirror_antitone)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel (Experiment Marks)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular step localAction)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps step_price)
open Stress.Fixed.Shell (mirror_smul)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (rescale shell_scale shell_linear stencil_price)
open Wall.Separation.Patch.Analytic.Parallel.Experiment renaming Window → Cutoff
open Wall.Separation.Patch.Analytic.Parallel (shell work reaction)
open Wall.Separation.Patch.Analytic.Parallel.Experiment
  (stencil_supported rate impulse actuate work_actuate)
open Delete.Exterior.Packing (History)
open Wall.Separation.Patch.Analytic.Parallel.Experiment
  (centralRow row_scale rescale_widths)
open Wall.Separation.Patch.Analytic.Parallel (probes)
open Wall.Separation.Patch.Density (axis_limit height vertical height_dist)
open Stress.Fixed.Construction (boxWord)
open scoped Classical Topology

namespace Flux

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {A B C D L r s q ε : ℝ} {p d e : ℕ} {X Y W : ι → Probe}
    {T : Fin 3 → ι → Probe} {f : Point 2 → ℝ}
variable {U : Ultrafilter ι} {a : ℝ → ι → ℤ} {b x y : ι → ℤ} {u v : ℝ}

structure Contour (U : Ultrafilter ι) (N : ι → ℕ) (T : Fin 3 → ι → Probe)
    (C : ℝ) : Prop where
  positive : 0 < C
  widths : ∀ j, Widths (U : Filter ι) N 3 C (T j)
  conserved : Thin (U : Filter ι) N (centralRow N T)
  measured : ∀ X, Walk.Priced (U : Filter ι) N X → Reflected (U : Filter ι) N 1 T X

theorem Contour.laws (h : Contour U N T C) (hX : Walk.Priced (U : Filter ι) N X) :
    Laws (U : Filter ι) N 1 T X :=
  ⟨h.measured _ hX,fun j => h.measured _ ⟨3,C,h.positive,h.widths j⟩,h.conserved⟩

def pair (W X Y : ι → Probe) (x y : ι → ℤ) (i : ι) : ℝ :=
  ∫ σ, (vertical (x i) (X i) σ * vertical (y i) (Y i) σ) * W i σ ∂vacuum

theorem pair_swap (W X Y : ι → Probe) (x y : ι → ℤ) :
    pair W X Y x y = pair W Y X y x := by
  funext i
  simp only [pair,mul_comm (vertical (x i) _ _)]

def trial (N : ι → ℕ) (W X Y : ι → Probe) (T : Fin 3 → ι → Probe)
    (a : ℝ → ι → ℤ) (b : ι → ℤ) (u v r : ℝ) : Experiment ι where
  N := N
  W := W
  X := X
  Y := Y
  T := rescale r T
  x t i := Pi.single 2 (a (u+t) i)
  y i := Pi.single 2 (b i)
  origin := height u
  fixed := height v
  unit := r

theorem read_pair (t : ℝ) (i : ι) :
    pair W X Y (a (u+t)) b i = (trial N W X Y T a b u v r).read [] t i := by
  simp only [pair,Experiment.read,Analytic.value,boxWord,Experiment.centers,
    Experiment.letters,trial,Parallel.positions,probes,Parallel.join,List.length_nil,
    Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.prod_univ_zero,mul_one,vertical]
  rfl

def Limit (l : Filter ι) (N : ι → ℕ) (x : ι → ℤ) (u : ℝ) : Prop :=
  Tendsto (fun i => (x i:ℝ)/N i) l (𝓝 u)

def Clear (l : Filter ι) (N : ι → ℕ) (W : ι → Probe) (u v : ℝ) : Prop :=
  ∃ r > (0:ℝ), r ≤ 1 ∧ 100*r ≤ dist (height u) (height v) ∧
    Parallel.Away l N W (height u) (height v) r

theorem Contour.around (h : Contour U N T C) (hn : Tendsto N (U : Filter ι) atTop)
    (hw : ∀ i, TestBound (W i) 1)
    (hX : Walk.Priced (U : Filter ι) N X) (hY : Walk.Priced (U : Filter ι) N Y)
    (ha : ∀ t, Limit (U : Filter ι) N (a t) t) (hb : Limit (U : Filter ι) N b v)
    (hc : Clear (U : Filter ι) N W u v) :
    Around (Point 2) (Fin 3) (U : Filter ι) (fun t => pair W X Y (a t) b) u := by
  obtain ⟨r,hr,hu,hg,he⟩ := hc
  let Z := trial N W X Y T a b u v r
  have hl : Laws (U : Filter ι) Z.N Z.unit Z.T Z.X := (h.laws hX).scale hr
  obtain ⟨p,A,hA,h₁⟩ := hX
  obtain ⟨d,B,hB,h₂⟩ := hY
  have hC : 0 < r^3*C := mul_pos (pow_pos hr _) h.positive
  have hz : Z.Fits (U : Filter ι) p d A B (r^3*C) := by
    refine ⟨hn,hr,hu,hg,he,?_,axis_limit hb,h₁,h₂,rescale_widths hr h.widths⟩
    intro t
    simpa only [Z,trial,Parallel.origin,height,add_smul] using axis_limit (ha (u+t))
  exact hz.around Current.bounded_twist hw hA hB hC (hl.first hz hw hA hB hC)
    (fun _ => .of_forall fun _ => read_pair _ _)

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
