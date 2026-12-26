module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Positive
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Continuity

/-! Continuity of the gain and arrow counts in the sample, and measurability of the per-leaf rates, with total division at zeros. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

theorem continuous_Z (s : ℝ) (i : Side E) :
    Continuous (fun x : Snapshot N V E => G.Z x.1 s x.2 (i,true)) :=
  (continuous_apply (i,true)).comp (Convert.continuous_scatter G s).snd

theorem continuous_T (s : ℝ) :
    Continuous (fun x : Snapshot N V E => G.T x.1 s x.2 true) :=
  continuous_pi fun i => (continuous_Z G s i).norm

theorem continuous_strength (s : ℝ) : Continuous (Rotation.strength G s) := by
  refine continuous_pi fun e => ?_
  have h := (continuous_apply e.1).comp (continuous_T G s)
  unfold Rotation.strength Leaf.strength
  split
  · exact ((continuous_apply e.1).comp ((Flow.continuous_amp G).comp continuous_fst)).mul h
  exact h.div_const s

theorem strength_nonneg {s : ℝ} (hs : 0 < s) (x : Snapshot N V E) :
    0 ≤ Rotation.strength G s x :=
  Leaf.strength_nonneg (Flow.amp_nonneg G x.1) hs (fun _ => norm_nonneg _)

theorem measurable_cross :
    Measurable (Function.uncurry Rotation.cross) := by
  unfold Function.uncurry Rotation.cross
  fun_prop

theorem measurable_spinRate [Fintype V] (i : Side E) :
    Measurable (fun q => Rotation.spinRate G q i) := by
  have h (p : Bool) : Measurable (fun q : Base N V E => G.A q.1 (corner G.u G.v i) p) :=
    (G.continuous_A _ _).measurable.comp measurable_fst
  have hc (p : Bool) : Measurable (fun q : Base N V E => q.2 (i.1,p)) :=
    (measurable_pi_apply _).comp measurable_snd
  exact (measurable_cross.comp ((h true).prodMk (h false))).add
    (measurable_cross.comp ((hc true).prodMk (hc false)))

theorem continuous_mixed (i : Side E) : Continuous (fun q => Rotation.mixed G q i) := by
  have h (p : Bool) : Continuous (fun q : Base N V E => G.A q.1 (corner G.u G.v i) p) :=
    (G.continuous_A _ _).comp continuous_fst
  have hc (p : Bool) : Continuous (fun q : Base N V E => conj (q.2 (i.1,p))) :=
    Complex.continuous_conj.comp ((continuous_apply _).comp continuous_snd)
  exact ((h false).mul (hc true)).add ((h true).mul (hc false))

theorem measurable_leafRate [Fintype V] [Fintype E] (s : ℝ) (i : Side E) :
    Measurable (fun x => Rotation.leafRate G s x i) := by
  have hu : Measurable (fun x : Snapshot N V E => Flow.unit G x.1 s x.2 i) :=
    (continuous_Z G s i).measurable.div (Complex.continuous_ofReal.measurable.comp
      ((continuous_Z G s i).norm.measurable))
  exact Complex.continuous_re.measurable.comp
    ((Complex.continuous_conj.measurable.comp hu).mul
      ((continuous_mixed G i).measurable.comp measurable_fst))

variable [Fintype V] [Fintype E] (t : E → ℝ) {s : ℝ}

theorem continuous_gain (hs : 0 < s) : Continuous (G.gain t s) :=
  continuous_iff_continuousAt.mpr fun x =>
    Leaf.continuousAt_tableGain (Leaf.src G.u G.v) (Leaf.dst V)
      (continuous_strength G s).continuousAt (continuousAt_const (y := Leaf.bias t))
      (strength_nonneg G hs x)

variable [DecidableEq V] [DecidableEq E]

theorem continuous_count (hs : 0 < s) (e : Leaf.Bond E) :
    Continuous (fun x => Arrow.mean (Leaf.src G.u G.v) (Leaf.dst V)
      (Rotation.strength G s x) (Leaf.bias t) e) :=
  continuous_iff_continuousAt.mpr fun x =>
    Leaf.continuousAt_mean (Leaf.src G.u G.v) (Leaf.dst V) e
      (continuous_strength G s).continuousAt continuousAt_const (strength_nonneg G hs x)

theorem continuous_U (hs : 0 < s) (i : Side E) :
    Continuous (fun x => Rotation.U G t s x i) :=
  (continuous_count G t hs (Leaf.k i)).sub (continuous_count G 0 hs (Leaf.k i))

theorem continuous_W (hs : 0 < s) (i : Side E) :
    Continuous (fun x => Rotation.W G t s x i) :=
  (continuous_count G t hs (Leaf.c i)).sub (continuous_count G 0 hs (Leaf.c i))

theorem measurable_rate (hs : 0 < s) (i : Side E) :
    Measurable (fun x => rate G t s x i) := by
  have hu := (continuous_U G t hs i).measurable
  have hw := (continuous_W G t hs i).measurable
  have hT := ((continuous_apply i).comp (continuous_T G s)).measurable
  exact (hu.mul ((measurable_spinRate G i).comp measurable_fst)).add
    ((measurable_const.mul ((hu.add hw).div hT)).mul (measurable_leafRate G s i))

theorem measurable_total (hs : 0 < s) : Measurable (Function.uncurry (total G t s)) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_rate G t hs i).comp (Rotation.continuous_snapshot G).measurable

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end
