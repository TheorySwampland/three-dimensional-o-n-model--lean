module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Geometry

/-! Joint continuity on the closed part of the parameter
space where the sensor stays away from the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame cut cut_compact cut_smooth)
open Critical NonGaussian Stress.Fixed Source.Motion Source.Lattice
open scoped Topology

variable {A : Type*} [TopologicalSpace A] {t s u : A → ℝ} {x : A → Point 2}
    {F : Frame} {w : Window} {h n : ℝ}

theorem geometry (ht : Continuous t) (hs : Continuous s) (hx : Continuous x)
    (hu : Continuous u) (hp : ∀ a, 0 < s a) (hh : 0 < h)
    (hd : ∀ a, h ≤ ‖atPoint (s a) (x a)‖) :
    Continuous (Function.uncurry (fun a => lengthLog (t a) (s a) (x a) (u a))) ∧
    Continuous (Function.uncurry (fun a => Source.Lattice.direction (t a) (s a) h (x a) (u a))) := by
  have hq : Continuous (fun a => atPoint (s a) (x a)) := hs.sqrt.neg.smul hx
  have hc : Continuous (fun a => chartScale (t a) (s a) (x a)) := by
    have hd' : Continuous (fun a => D (s a) (x a)) :=
      continuous_const.add (continuous_iff_continuousAt.mpr (fun a =>
        curvature_limit (hs.tendsto a) (hx.tendsto a)))
    exact (ht.add (hd'.log fun a => (D_pos (hp a).le _).ne')).rexp.div hs.sqrt
      (fun a => (sqrt_pos.mpr (hp a)).ne')
  have hi := hc.inv₀ fun a => (chartScale_pos _ (hp a) _).ne'
  constructor
  · rw [continuous_iff_continuousAt]
    intro p
    exact length_limit ((ht.comp continuous_fst).tendsto p) ((hs.comp continuous_fst).tendsto p)
      ((hx.comp continuous_fst).tendsto p) ((hu.comp continuous_fst).tendsto p)
      (continuous_snd.tendsto p) (hp p.1)
  exact transported (hq.comp continuous_fst) ((hi.comp continuous_fst).smul continuous_snd)
    (hu.neg.comp continuous_fst) hh (fun p => hd p.1)

theorem coefficient_continuous (ht : Continuous t) (hs : Continuous s) (hx : Continuous x)
    (hu : Continuous u) (hp : ∀ a, 0 < s a) (w : Window) (ε : ℝ) (y : Point 2) :
    Continuous (fun a => coefficient w (t a) (s a) ε (x a) (u a) y) := by
  rw [continuous_iff_continuousAt]
  intro a
  have he := distanceSq_limit (ht.tendsto a) (hs.tendsto a) (hx.tendsto a)
    (hu.tendsto a) (tendsto_const_nhds (x := y)) (hp a)
  have hv := vector_limit (ht.tendsto a) (hs.tendsto a) (hx.tendsto a)
    (tendsto_const_nhds (x := y)) (hp a)
  exact (tendsto_const_nhds.mul
    ((smoothTransition.continuous.tendsto _).comp ((he.div_const ε).sub_const 1))).mul
    (hv.const_mul 2)

theorem moment_continuous [CompactSpace A] [FirstCountableTopology A]
    (ht : Continuous t) (hs : Continuous s) (hx : Continuous x)
    (hu : Continuous u) (hp : ∀ a, 0 < s a) (hh : 0 < h)
    (hd : ∀ a, h ≤ ‖atPoint (s a) (x a)‖)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : 0 < w.f) (ε : ℝ) :
    Continuous (fun a => moment F w (t a) (s a) ε h (x a) (u a)) := by
  obtain ⟨hL,hB⟩ := geometry ht hs hx hu hp hh hd
  exact continuous_finsetSum _ fun z _ => continuous_const.mul
    ((coefficient_continuous ht hs hx hu hp w ε (F.position z)).mul
      (response hν hρ hA (cut_smooth w.f).continuous (cut_compact hf) hL hB w.u w.v z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity
end
