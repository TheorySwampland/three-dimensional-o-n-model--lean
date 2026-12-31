module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Instrument

/-! Realize the finite experiment from the local observations,
the neutral background and the linear response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
variable {s : Resolution} {I : Type} [Fintype I] {Q : FieldLaw 2}

namespace Device

variable (d : Device s I)

theorem small (m : ℕ) (i : Fin (s.count m)) : (d.grid m).size (d.a m i) ≤ 1/2 :=
  d.toInstrument.small m (d.bound m i)

def layout (m : ℕ) : Layout (d.grid m) (d.a m) where
  side := s.side m
  pair := s.pair m
  square := s.square m
  covers := s.covers m
  weight := d.weight m
  near i hi j := (d.localize m i j).mono
    (Planar.Recovery.Strong.Magnetic.info_mono (s.cap_side m hi)) le_rfl
  moves := d.moves m

variable (L : ∀ m, Fin (s.count m) → Fin (s.count m) → I → Field 2)
    (hL : ∀ m i j a f, s.cut m j f = 0 → L m i j a f = 0)
    (hr : ∀ m i j a (f : Upper),
      L m i j a f.val = L m (s.pair m i) (s.pair m j) a (mirrorTest f.val))

def mesh : Mesh I Space where
  count := s.count
  grid := d.grid
  a := d.a
  small := d.small
  layout := d.layout
  center := s.center
  radius := s.radius
  pos := s.pos
  width := s.shrinks
  half := half
  isOpen := half_open
  side m i := (s.side_iff m i).mpr
  isometry m i j := by
    change dist (s.center m (s.pair m i)) (s.center m (s.pair m j)) = _
    rw [s.center_pair,s.center_pair,flip_dist]
  chart := embed
  continuous := embed_continuous
  positive := fun x hx => (embed_half x).mpr hx
  link := L
  localize m i j a f h := s.cut_local m fun he => h (hL m i j a f he)
  reflect := hr

theorem partition (m : ℕ) (f : SpinTest 2) :
    ((d.mesh L hL hr).trial Q m).partition f =
      ∫ ω, ∏ i, (1 + ∑ a, (d.grid m).read i a ω *
        (d.a m i a + (∑ j, L m i j a) f)) ∂Q.toMeasure :=
  Grid.partition (d.grid m) Q (d.a m) _ (d.small m) f

end Device

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
