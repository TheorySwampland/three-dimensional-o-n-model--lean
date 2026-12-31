module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Drawn

/-! Compare the actual terminal experiment with the stationary printed
value. Each orbit uses the same marker, shell layout and physical period. -/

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
open Seed (physical)
open Profile (Realizes arcMap)
open WordJet (Direction)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Network.Flow.Mark (Space)
variable {a} {M : ℕ} {α : ℝ} {V : Spectrum s 3}
    {t z : MvPowerSeries (Fin r) ℝ}
    {L : Space (MvPowerSeries (Fin r) ℝ) →ₗ[MvPowerSeries (Fin r) ℝ]
      MvPowerSeries (Fin r) ℝ}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {κ : Type} {F : Network.Flow.Frame κ} {τ : Spacing} {ε : ℝ}
local notation "π₀" => Letter.Period.Separated.project a.drift M

def sample (v : Model Q Δ m (A × Tag.Bits)) (g k j : ℕ) :=
  panel v.K (shell m g (thickness k j)) (Seed.mark v)

theorem reaches (hp' : Prepared a V (physical v h hp) t α) (hα : Δ < α)
    (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ n ≤ M, PowerSeries.coeff n (φ (complexSeries _ (a.drift i))) = 0)
    (hz : constantCoeff z = 1)
    (he : a.eval M z = kernel a M (label V (physical v h hp) ∘ (fun _ => 0)) (region line))
    (hs : ∀ n (l : Fin n → Fin 2) (x : Cloud n), Function.Injective x → ∀ d : Critical.Spacing,
      π₀ (Seed.character a M t d.val)^n *
        π₀ (kernel a M (label V (physical v h hp) ∘ l) (region (d.val • x))) =
        π₀ (kernel a M (label V (physical v h hp) ∘ l) (region x)))
    (hL : Seed.Projects a M V (physical v h hp) t z L)
    (hF : F.period = (width m:ℝ)) (hτ : τ.val ≤ 1) (hε : 0 ≤ ε)
    (g k : ℕ)
    (hrel : ∀ q (D : Stencil q), D.Separate ε →
      Seed.Released a (physical v h hp) ρ M t D.x D.c
        (fun i => Seed.scale a t z (D.d i).val) (fun j => sample v g k j (D.order m j)))
    (u : F.Tone) (w : Multiset (Cut.Atom (Contact.form u)))
    (hw : Geometry.Safe F.ratio.val ε (Geometry.scene u) w) :
    Profile.Reaches (Seed.source a) φ M (fun j => sample v g k j
      (Short.code τ (Signal.step F j) F.period F.ratio.val (Geometry.scene u) w))
      (arcMap φ (Seed.print τ u w L)) := by
  let D := Stencil.drawn τ u w
  let Y := fun j => shell m g (thickness k j)
  have hd : D.Separate ε := Stencil.separate_drawn τ u w hτ hε hw
  have hi := D.injective hε hd
  simp only [Stencil.code τ u w hF _ hw]
  exact Seed.draw M hp' hα hr ha hk hz distinct he hs hi (Seed.stencil M hp' hL u w hi)
    (fun j => arrange (Y j) D j v)
    (fun j => complete v.K (Y j) (Seed.mark v) (D.order m j))
    (.of_forall fun j => reports a (Y j) (Seed.mark v) (D.order m j))
    (fun i => .of_forall fun j => pair a h hp (Y j) D j i) (hrel _ D hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
