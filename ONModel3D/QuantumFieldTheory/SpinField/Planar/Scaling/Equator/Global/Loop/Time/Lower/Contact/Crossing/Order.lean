module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Time
import UniqueCFT.Conformal.Spectrum.Unique
import Mathlib.Tactic.Linarith

/-! The two ordered products of physical time and observables on opposite vertical strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Set Complex Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Diamond.Domain (TubeAxis)
open Light (Index)
open Light.Plane (Hilbert time)
open NonGaussian (betaChi)
open scoped Topology

private theorem act_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : TubeAxis E) {p : ℂ → ℂ} {g : ℂ → E} {z : ℂ}
    (hp : DifferentiableAt ℂ p z) (hg : DifferentiableAt ℂ g z) (hz : 0 < (p z).im) :
    DifferentiableAt ℂ (fun w => D.act (p w) (g w)) z := by
  have ho : {w : ℂ | 0 < w.im} ∈ 𝓝 (p z) :=
    (isOpen_lt continuous_const continuous_im).mem_nhds hz
  have hd := (((D.upper (g z)).hol.differentiableAt ho).comp z hp).hasDerivAt.tendsto_slope
  have hs : Tendsto p (𝓝[≠] z) (𝓝[{w : ℂ | 0 ≤ w.im}] (p z)) := by
    have hl := hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
    exact tendsto_nhdsWithin_iff.mpr ⟨hl,(hl.eventually ho).mono fun w hw =>
      (show 0 < (p w).im from hw).le⟩
  have he := D.tendsto_apply hz.le hs hg.hasDerivAt.tendsto_slope
  refine (hasDerivAt_iff_tendsto_slope.mpr ((he.add hd).congr' ?_)).differentiableAt
  exact .of_forall fun w => by
    simp only [slope_def_module,Function.comp_apply,map_smul,map_sub,← smul_add,sub_add_sub_cancel]

private theorem act_cont {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : TubeAxis E) {p : ℂ → ℂ} {g : ℂ → E} {S : Set ℂ}
    (hp : ContinuousOn p S) (hg : ContinuousOn g S) (hi : ∀ z ∈ S, 0 ≤ (p z).im) :
    ContinuousOn (fun z => D.act (p z) (g z)) S := by
  intro z hz
  refine D.tendsto_apply (hi z hz) (tendsto_nhdsWithin_iff.mpr ⟨hp z hz,?_⟩) (hg z hz)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact hi w hw

private theorem act_hol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : TubeAxis E) {S : Set ℂ} (hS : IsOpen S) {p : ℂ → ℂ} {g : ℂ → E}
    (hp : Differentiable ℂ p) (hg : DifferentiableOn ℂ g S) (hi : ∀ z ∈ S, 0 < (p z).im) :
    DifferentiableOn ℂ (fun z => D.act (p z) (g z)) S :=
  fun z hz => (act_at D (hp z) (hg.differentiableAt (hS.mem_nhds hz)) (hi z hz)).differentiableWithinAt

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
  {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
  (ht : Tendsto t U atTop) (s : ℝ)
  (X Y : Hilbert hν hV ht →L[ℂ] Hilbert hν hV ht) (x y : Hilbert hν hV ht)

def plus (z : ℂ) : ℂ :=
  inner ℂ x (time hν hV ht (((s : ℂ)-z)*I)
    (X (time hν hV ht (z*I) (Y (time hν hV ht ((s : ℂ)*I) y)))))

def minus (z : ℂ) : ℂ :=
  inner ℂ x (time hν hV ht ((s : ℂ)*I)
    (Y (time hν hV ht ((-z)*I) (X (time hν hV ht (((s : ℂ)+z)*I) y)))))

theorem plus_holomorphic : DifferentiableOn ℂ (plus hν hV ht s X Y x y) {z : ℂ | 0 < z.re ∧ z.re < s} := by
  let D := Surface.clockAxis hν hV ht
  have ho : IsOpen {z : ℂ | 0 < z.re ∧ z.re < s} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hfirst := act_hol D ho (p := fun z => z*I) (g := fun _ => Y (time hν hV ht ((s : ℂ)*I) y))
    (by fun_prop) (differentiableOn_const _) (fun z hz => by simpa using hz.1)
  have hsecond := act_hol D ho (p := fun z => ((s : ℂ)-z)*I) (by fun_prop)
    (X.differentiable.comp_differentiableOn hfirst) (fun z hz => by simpa using sub_pos.mpr hz.2)
  exact (innerSL ℂ x).differentiable.comp_differentiableOn hsecond

theorem plus_continuous : ContinuousOn (plus hν hV ht s X Y x y) {z : ℂ | 0 ≤ z.re ∧ z.re ≤ s} := by
  let D := Surface.clockAxis hν hV ht
  have hfirst := act_cont D (S := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ s}) (p := fun z => z*I)
    (g := fun _ => Y (time hν hV ht ((s : ℂ)*I) y))
    (by fun_prop) continuousOn_const (fun z hz => by simpa using hz.1)
  have hsecond := act_cont D (p := fun z => ((s : ℂ)-z)*I) (by fun_prop)
    (X.continuous.comp_continuousOn hfirst) (fun z hz => by simpa using sub_nonneg.mpr hz.2)
  exact (innerSL ℂ x).continuous.comp_continuousOn hsecond

theorem minus_holomorphic : DifferentiableOn ℂ (minus hν hV ht s X Y x y) {z : ℂ | -s < z.re ∧ z.re < 0} := by
  let D := Surface.clockAxis hν hV ht
  have ho : IsOpen {z : ℂ | -s < z.re ∧ z.re < 0} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hfirst := act_hol D ho (p := fun z => ((s : ℂ)+z)*I) (g := fun _ => y)
    (by fun_prop) (differentiableOn_const _) (fun z hz => by
      simpa using (show 0 < s+z.re by linarith only [hz.1]))
  have hsecond := act_hol D ho (p := fun z => (-z)*I) (by fun_prop)
    (X.differentiable.comp_differentiableOn hfirst) (fun z hz => by simpa using neg_pos.mpr hz.2)
  exact (innerSL ℂ x).differentiable.comp_differentiableOn
    ((time hν hV ht ((s : ℂ)*I)).differentiable.comp_differentiableOn
      (Y.differentiable.comp_differentiableOn hsecond))

theorem minus_continuous : ContinuousOn (minus hν hV ht s X Y x y) {z : ℂ | -s ≤ z.re ∧ z.re ≤ 0} := by
  let D := Surface.clockAxis hν hV ht
  have hfirst := act_cont D (S := {z : ℂ | -s ≤ z.re ∧ z.re ≤ 0}) (p := fun z => ((s : ℂ)+z)*I)
    (g := fun _ => y) (by fun_prop) continuousOn_const (fun z hz => by
      simpa using (show 0 ≤ s+z.re by linarith only [hz.1]))
  have hsecond := act_cont D (p := fun z => (-z)*I) (by fun_prop)
    (X.continuous.comp_continuousOn hfirst) (fun z hz => by simpa using neg_nonneg.mpr hz.2)
  exact (innerSL ℂ x).continuous.comp_continuousOn
    ((time hν hV ht ((s : ℂ)*I)).continuous.comp_continuousOn
      (Y.continuous.comp_continuousOn hsecond))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
