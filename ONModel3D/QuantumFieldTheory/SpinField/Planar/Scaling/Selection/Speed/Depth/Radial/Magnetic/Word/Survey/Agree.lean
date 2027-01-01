module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Recorded

/-! Stationary comparison is independent of how the printed
family was extended outside the tuned labels. In particular it
applies to the representative used to build the physical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Advances Cloud snap region)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances other_zero coord rotate_coord column_label)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open scoped Classical Topology


open Recovery.Letter
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Seed (Stencil)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (hp : 0 < entry v.system v.W 0 0)
open Profile (Realizes arcMap)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled canonical canonical_printed unweight)
open Network.Flow.Mark (Book gram)
open UniqueCFT.Rigidity.Arc (complexSeries)
open WordJet (Direction)

variable {a} {κ : Type} [Fintype κ] [DecidableEq κ] {F : Network.Flow.Frame κ}
    {c : Book κ} {α ε β : ℝ} {g k : ℕ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {D : Module.Basis (Fin r) ℝ X}
    {p : ℤ → Letter.Pattern (A × Tag.Bits) → MvPowerSeries (Fin r) ℝ}
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {G : Arm.Rate} {C H : ℝ} {d : ℕ → ℝ} {N : ℕ → ℕ} {R : ℕ → F.Tone → ℝ}
local notation "J" => MvPowerSeries (Fin r) ℝ

open Asymptotics
open Meet (PositiveScale)
variable {w E : ℕ → ℝ}

set_option maxHeartbeats 1800000 in
theorem agrees (hv : Verified v) (hg : 0 < g) (hε : 8 ≤ (g:ℝ)*ε)
    (u : Fields a α) (hu : u.seed = Seed.physical v h hp) (hα : Δ < α)
    (hF : F.period = (width m:ℝ)) (hτ : c.unit.val ≤ 1)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Geometry.Margin ε c.inner c.outer) (he : F.ends = c.ends)
    {V : Module.End J (κ → J)} (hV : ∀ y, gram F u.form (V y) = y)
    {T : Network.Flow.Family → J} (hT : c.Printed u.form V F T)
    (hlim : Selection.Layer.Word.Limits l D U p) (h₀ : p 0 = Seed.source a)
    (hstep : ∀ j x, p (j+1) x = subst (Letter.step a.drift) (p j x))
    (hw : PositiveScale l w) (hE : ∀ᶠ s in l, 0 ≤ E s) (hej : Meet.window w =o[l] E)
    (hs : Contact.Factors l F c.base c.inner c.outer (Meet.Weight.threshold w E)
      (Meet.Weight.actual w E)
      (Short.slot c.unit c.base c.left c.right (Profile.sample (sample v g 4) U)) R G C) :
    Profile.Compares l F β D (fun i => complexSeries _ (a.drift i))
      (Short.read c.unit c.base c.left c.right (Profile.sample (sample v g 4) U))
      (fun t => complexSeries _ (scaled F T β t)) := by
  have heq : scaled F T β = scaled F (canonical c F u.form V) β := by
    funext t
    rw [scaled,scaled,Letter.Period.Magnetic.Print.same hT
      (canonical_printed c F u.form V) t.val.property.1 t.property]
  rw [heq]
  exact recorded h hp hv hg hε u hu hα hF hτ hA hB hm he hV hlim h₀ hstep hw hE hej hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
