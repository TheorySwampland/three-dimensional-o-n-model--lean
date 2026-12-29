module

public import UniqueCFT.Entropy.Loop.ForceWork

/-! Both signs of the second circular shoulder. All pressures are
read at the same point of the first convex arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Shoulder (left joint abscissa rise point)

def joined (r a X b : ℝ) : Set ℂ :=
  left r a ∩ {z | z.re < abscissa X b (-z.im)}

def mixed (S : Finset Sweep.Site → ℝ) (r R b θ : ℝ) :=
  TwoSided.pressure S (joint r b R b) (-point r b (rise r θ))

def same (S : Finset Sweep.Site → ℝ) (r X b θ : ℝ) :=
  TwoSided.pressure S (joined r b X b) (-point r b (rise r θ))

variable {Ω : Type*} [MeasurableSpace Ω] {r a X b θ : Ω → ℝ}

theorem measurable_joined (hr : Measurable r) (ha : Measurable a)
    (hX : Measurable X) (hb : Measurable b) :
    MeasurableSet {z : Ω × ℂ | z.2 ∈ joined (r z.1) (a z.1) (X z.1) (b z.1)} :=
  (Shoulder.measurable_left hr ha).inter (measurableSet_lt
    (Complex.measurable_re.comp measurable_snd)
    (Shoulder.measurable_abscissa (hX.comp measurable_fst) (hb.comp measurable_fst)
      (Complex.measurable_im.comp measurable_snd).neg))

theorem joined_measurableSet (r a X b : ℝ) : MeasurableSet (joined r a X b) :=
  (measurable_id'.prodMk measurable_id') (measurable_joined
    (r := fun _ : ℂ => r) (a := fun _ => a) (X := fun _ => X) (b := fun _ => b)
    measurable_const measurable_const measurable_const measurable_const)

theorem measurable_mixed (S : Finset Sweep.Site → ℝ) (hr : Measurable r)
    (hX : Measurable X) (hb : Measurable b) (hθ : Measurable θ) :
    Measurable (fun z => mixed S (r z) (X z) (b z) (θ z)) :=
  TwoSided.measurable_pressure S (Shoulder.measurable_joint hr hb hX hb)
    (Shoulder.measurable_point hr hb (Shoulder.measurable_rise hr hθ)).neg

theorem measurable_same (S : Finset Sweep.Site → ℝ) (hr : Measurable r)
    (hX : Measurable X) (hb : Measurable b) (hθ : Measurable θ) :
    Measurable (fun z => same S (r z) (X z) (b z) (θ z)) :=
  TwoSided.measurable_pressure S (measurable_joined hr hb hX hb)
    (Shoulder.measurable_point hr hb (Shoulder.measurable_rise hr hθ)).neg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
