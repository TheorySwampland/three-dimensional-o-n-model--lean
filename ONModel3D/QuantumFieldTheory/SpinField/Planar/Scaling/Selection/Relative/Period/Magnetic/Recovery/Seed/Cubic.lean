module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Displacement

/-! The ordinary insertion identities and the common spectral recurrence give the two remote identities for position changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular)
open Selection.Return.Local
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

open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic.Short.Free (Fields)
open Magnetic.Germ (sample specialize)
open Network.Flow (Family Wide)
open Network.Flow.Mark.Book (Remote)
open Network.Flow.Slot (Mass Room)
open scoped Matrix

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} (U : Fields a α) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (u : Fin r → Jet ℂ n) {κ : Type} {F : Network.Flow.Frame κ} {η : Wide} {q : ℝ}
local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "E₀" => Short.Cubic.embedding (J := Q₀) M U π₀ w

open Network.Flow.Slot (scale)
open Insertion (density)
open QFTInfra.Foundation (Point)
variable {p w U u} {P : Probes n F q} {R₀ : Family → Jet ℂ n}
    {V : Values n (Mass F q)} (hV : Recognizes p w U u ψ P V)
    (hp : Full.Chart η P R₀) (hr : Initial.Place.Invariant F R₀)
    (hu : Response.Moves a (M+1) w ψ u)
    (hl : Axis.Mixed.Laws p w U.spectrum U.seed U.ratio (Response.lower a (M+1) ψ))
    {γ : ℝ} (room : Room F q η γ) (h₀ : 0 ≤ q)
    {O : Family} (ho : Network.Flow.Mark.Exterior O) (hO : Remote F O)
    (j : ℕ) {x : Point 2} (hx : ‖x‖ + (scale F j).val*q ≤ q)


theorem real_pair (P : Probes n F q) (O : Family) (d : ℝ) (V : Values n (Mass F q)) :
    pair (P O) (d • V) = d • pair (P O) V := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,← Recovery.probe_apply,map_smul,map_smul,Recovery.probe_apply,sub_self]

variable (ht : Determines P)

include hV hp hr hu hl ht in
theorem centered (l : ℕ) (O : Family) (ho : Remote F O) :
    pair (P O) (shrinkJet room l V) =
      pair (P O) ((scale F l).val^3 • V) := by
  rw [← sub_eq_zero,← pair_sub]
  refine ht _ (fun T hT hT' => ?_) O ho
  rw [pair_sub,sub_eq_zero,real_pair,hV T hT hT']
  have hq : 0 ≤ q := (by norm_num : (0:ℝ) ≤ 1/3).trans room.lower
  have he := location hV hp hr room.fit room.upper hu hl
    (Local.Point.single q F l hq) (single_inside room.upper _) hT hT'
  simp_rw [Local.Point.single_eq η room.fit.one room.upper hq room] at he
  exact he

variable {J : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q)}
    {l : List ℝ} {C β : ℝ} (hJ : SpectrumBound room P J l C β)

include hV hp hr hu hl ht hJ in
theorem expand_cubic (ha : Smooth.Available s) {I : Values n (Mass F q)}
    (hc : ∀ d O, Remote F O →
      pair (P O) (shrinkJet room d I - (scale F (j+d)).val^3 • V) =
        pair (P O) (J d I)) :
    Expansion room h₀ P J j V I where
  cubic := centered hV hp hr hu hl room ht
  packed := hc
  shifted _ hy _ := remote_vanish hJ ht _ (fun _ hT hT' L =>
    displacement_limit hV hp hr hu hl room h₀ hT hT' j hy ha L)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
