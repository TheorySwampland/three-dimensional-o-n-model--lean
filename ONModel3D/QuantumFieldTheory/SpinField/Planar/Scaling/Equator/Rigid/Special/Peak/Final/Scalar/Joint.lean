module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Primitive

/-! Joint dependence of both partial derivatives inside
the positive curvature region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Scalar

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Peak.Exchange

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hw : 0 < w.f)

include hν hρ hA hw

theorem continuous_change {t s : A → ℝ}
    (ht : Continuous t) (hs : Continuous s) (hp : ∀ a, 0 ≤ s a) (u v : ℝ) :
    Continuous (fun a => change F w (t a) (s a) u v) := by
  obtain ⟨hL,hD⟩ := continuous_length ht hs hp
  have hB : Continuous (Function.uncurry (fun a => velocity (t a) (s a) u v 0)) := by
    change Continuous (fun p : A × Point 2 => velocity (t p.1) (s p.1) u v 0 p.2)
    simp only [velocity,zero_mul,add_zero,exp_zero,mul_one]
    exact continuous_const.add (continuous_const.mul hD)
  have hf := Continuity.source hν (window hw).1 (window hw).2 hL
  have hi := Continuity.insert hν hρ hA hf hL w.u 0
  have hd := (Continuity.variation hν hf hL hB).field hρ
  have hh := Continuity.differentiated hν hρ hA hf hL hB w.u 0
  exact (Continuity.tilted hρ hf hh).add (Continuity.covariance hρ hf hi hd)

theorem positive {t s : A → ℝ}
    (ht : Continuous t) (hs : Continuous s) (hp : ∀ a, 0 < s a) :
    Continuous (fun a => Seam.P F w (t a) (s a)) ∧
    Continuous (fun a => slope F w (t a) (s a)) ∧
    Continuous (fun a => rate F w (t a) (s a)) := by
  have hh := continuous_P hν hρ hA hw ht hs (fun a => (hp a).le)
  have he := continuous_change hν hρ hA hw ht hs (fun a => (hp a).le)
  have hc : Continuous (fun a => exp (3*t a)) := (continuous_const.mul ht).rexp
  exact ⟨hh,hc.mul ((he 0 1).mul (hs.inv₀ (fun a => (hp a).ne'))),
    (continuous_const.mul hh).add (hc.mul (he 1 0))⟩

theorem joint (x : ℝ) :
    Joint x (Seam.P F w) ∧ Joint x (slope F w) ∧ Joint x (rate F w) := by
  let S := Icc (0:ℝ) 1 ×ˢ Peak.Exchange.band x
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨hp,hq,hr⟩ := positive hν hρ hA hw
    (continuous_subtypeVal.fst : Continuous (fun a : S => a.val.1)) continuous_subtypeVal.snd
    (fun a => (exp_pos _).trans_le a.property.2.1)
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr hp,continuousOn_iff_continuous_domRestrict.mpr hq,
    continuousOn_iff_continuous_domRestrict.mpr hr⟩

theorem smooth (x : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Peak.Exchange.Smooth x (Seam.P F w t) (slope F w t) := by
  obtain ⟨hp,hq,_⟩ := joint hν hρ hA hw x
  exact ⟨hp.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨ht,h⟩),
    hq.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨ht,h⟩),
    fun _ hs => curvature_derivative hν hρ hA hw t ((exp_pos _).trans hs.1)⟩

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
