module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain

/-! Join the printed stationary family to the rounded stencil. The
numerator and every pair are read on one arc of the same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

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

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)

variable {q : ℕ} {α : ℝ} {V : Spectrum s 3}
    {p : Letter.Period.Magnetic.Short.Spin.Seed v} {t : MvPowerSeries (Fin r) ℝ}


open Letter.Period.Magnetic.Short
open Profile (reduce)
local notation "π₀" => Letter.Period.Separated.project a.drift M
variable {a} {z : MvPowerSeries (Fin r) ℝ}

open Network.Flow (Family Item)
open Network.Flow.Mark (Space Leg)
variable {L : Space (MvPowerSeries (Fin r) ℝ) →ₗ[MvPowerSeries (Fin r) ℝ]
  MvPowerSeries (Fin r) ℝ}

open Profile (Realizes Tracks arcMap Panel)
open WordJet (Direction)
open UniqueCFT.Rigidity.Arc (complexSeries)
variable {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
  {T : ℕ → Panel A}

open Network.Flow.Mark (token)
open Magnetic.Word.Geometry (scene Safe)
variable {κ : Type} {F : Network.Flow.Frame κ} {τ : Spacing} {ε : ℝ}

def print (τ : Spacing) (u : F.Tone) (w : Multiset (Cut.Atom (Contact.form u)))
    (L : Space R →ₗ[R] R) :=
  L (w.map (token R ∘ Cut.label τ F.ratio.val F.ratio.property (scene u))).prod

theorem stencil (h : Prepared a V p t α) (hL : Projects a M V p t z L)
    (u : F.Tone) (w : Multiset (Cut.Atom (Contact.form u)))
    (hi : Function.Injective (Stencil.drawn τ u w).x) :
    let D := Stencil.drawn τ u w
    Matches a M V p D.x D.c (fun i => scale a t z (D.d i).val) (print τ u w L) := by
  let f := Cut.label τ F.ratio.val F.ratio.property (scene u)
  let W := Network.Flow.Mark.Source.list f w
  have he : ∀ i, locations W i =
      Signal.shift F.ratio.val (scene u) + (Stencil.drawn τ u w).x i := by
    intro i
    change (f (w.toList.get i)).1 =
      _ + Signal.place F.ratio.val (scene u) (w.toList.get i)
    unfold f
    rw [Signal.place,add_comm,sub_add_cancel,Cut.label_loc]
  have hc : (Stencil.drawn τ u w).c = (fun i => (W.2 i).pin.2.2) := by
    funext i
    exact (Cut.label_color τ _ F.ratio.property _ _).symm
  dsimp only
  rw [hc,print,← Network.Flow.Mark.Source.list_word]
  exact family M h hL W hi he

theorem draw (h : Prepared a V p t α) (hα : Δ < α)
    (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ n ≤ M, PowerSeries.coeff n (φ (complexSeries _ (a.drift i))) = 0)
    (hz : constantCoeff z = 1)
    {P : Cloud 2} (hP : Function.Injective P)
    (he : a.eval M z = kernel a M (label V p ∘ (fun _ => 0)) (region P))
    (hs : ∀ n (l : Fin n → Fin 2) (x : Cloud n), Function.Injective x → ∀ d : Spacing,
      π₀ (character a M t d.val)^n * π₀ (kernel a M (label V p ∘ l) (region (d.val • x))) =
        π₀ (kernel a M (label V p ∘ l) (region x)))
    {D : Stencil q} (hi : Function.Injective D.x)
    {Z : MvPowerSeries (Fin r) ℝ}
    (hm : Matches a M V p D.x D.c (fun i => scale a t z (D.d i).val) Z)
    (e : ∀ j, Fin q ≃ ↥(T j).legs)
    (hfull : ∀ j, ∀ i, i ∈ (T j).legs)
    (hpos : ∀ᶠ j in atTop,
      (∀ o ∈ (T j).atoms, 0 < (T j).mass (source a) ((T j).joint o)) ∧
      ∀ o i, 0 < (T j).mass (source a) ((T j).marginal o i))
    (hpair : ∀ i, ∀ᶠ j in atTop,
      Profile.scalar (source a) ((T j).pair (e j i).val) =
        actual a p (fun _ => 0 : Fin 2 → Fin 2) (sites (snap m j ((D.d i).val • P))))
    (hrel : Released a p ρ M t D.x D.c (fun i => scale a t z (D.d i).val) T) :
    Profile.Reaches (source a) φ M T (arcMap φ Z) := by
  have hp (i : Fin q) : Function.Injective ((D.d i).val • P : Cloud 2) := by
    intro u v huv
    exact hP ((smul_right_injective (Fin 3 → ℝ) (D.d i).property.ne') huv)
  have hh (i : Fin q) := reference M hP hz he hs (D.d i)
  exact calibrated M h hα hi hr ha hk (fun i => scale_pos h hz (D.d i).property) hm hp hh e
    (valid M h hα hr ha hk hp hh e hfull hpos hpair)
    (fun i => (hpair i).mono fun j hj => congrArg ρ hj) hrel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
