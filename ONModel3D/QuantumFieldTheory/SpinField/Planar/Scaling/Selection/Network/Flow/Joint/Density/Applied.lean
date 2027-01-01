module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Gauged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote

/-! Apply the magnetic pair rule to all four scales of a printed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open Network.Flow.Mark (word token view phi)
open Network.Flow.Slot (shrinkBy)
open Spin (Seed label Prepared)
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

namespace Fields

variable {a} {α : ℝ} (u : Fields a α) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "χ" => u.charge M
local notation "H" => u.read M φ
local notation "W" => label u.spectrum u.seed


open Network.Flow (Fit Tuning Wide)
open Network.Flow.Mark (Book Trace)
open Network.Flow.Slot (Gauge Placement Room)

variable {κ ι : Type} [Fintype ι] {F : Network.Flow.Frame κ} {η : Wide}
    {N : Tuning κ} {o : F.Tables} {x : (ι → ℝ) → Network.Table.Map F.Tone}
    {t : Trace ι J} {l n : ℕ}

local notation "c₀" => Network.Flow.Slot.factor o η ∘ x

open Network.Flow (Steady)
open Network.Flow.Joint.Density (Gauged ratio scalar)
open Letter.Period.Magnetic.Germ (sample sample_zero)

theorem magnetic_ratio [Fintype κ] (hs : u.Scales M φ)
    {c : Book κ} {D : Module.End J (κ → J)}
    (h : Fit F) (hm : ∃ m : ℤ, F.ends.unit.val = F.period^m)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (ρ : J →+* ℝ) (hρ : ∀ f, ρ (t.take f) = f 0)
    (hd : c.Printed H D F (t.diagram o η x))
    {V : Family → ℝ} (hV : Steady F.cost F.period_pos o V)
    (k : ℕ) (hp : ∀ j, F.fee (F.gaugePair k j) ≤ F.bound) (hn : Network.Flow.bounded ((F.couples o k).form V) 1 ≠ 0) :
    t.take (scalar o η x (F.gauge hV k hn) ()) = φ (χ (F.period^k)) := by
  refine Network.Flow.Joint.Density.ratio hV k hn hx hx₀ t hp ρ hρ (u.character M φ) (fun i => ?_)
  have hv := Print.legal_pair h k i
  rw [c.state_eq H D hd hv (Print.tuned_pair hm _ _),c.plain H D h hv
    (Network.Flow.Frame.couple_plain _ _)]
  exact u.couple M φ hs _ _

local notation "R₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M

set_option maxHeartbeats 1200000 in
theorem gauged [Fintype κ] {c : Book κ} {D : Module.End (R₀) (κ → R₀)}
    (h : Fit F) (hm : ∃ m : ℤ, F.ends.unit.val = F.period^m)
    {y : (Fin r → ℝ) → Network.Table.Map F.Tone}
    (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = F.slice o η.width)
    (hd : c.Printed (J := R₀) (u.read (J := R₀) M π₀) D F
      ((Trace.jet a.drift M).diagram o η y))
    {V : Family → ℝ} (hV : Steady F.cost F.period_pos o V)
    (π : Letter.Period.Separated.Quotient a.drift M →ₐ[ℝ] J) :
    Gauged y a.drift M π (π ∘ (π₀) ∘ χ) hV η := by
  intro k hp hn
  have ht := magnetic_ratio (J := R₀) (ι := Fin r) (κ := κ) (F := F)
    (η := η) (o := o) (x := y) (t := Trace.jet a.drift M) (φ := Letter.Period.Separated.project a.drift M) M u
  exact congrArg π (ht (u.projected M) h hm hy hy₀
    (Letter.Period.Separated.residue (M := M) a.experiment.zero).toRingHom
    (sample_zero a.drift M a.experiment.zero) hd hV k hp hn)

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
