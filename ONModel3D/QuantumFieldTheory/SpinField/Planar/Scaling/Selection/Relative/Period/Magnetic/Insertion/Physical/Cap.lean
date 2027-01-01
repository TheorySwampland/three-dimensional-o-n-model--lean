module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Complete

/-! The opposite half-region contribution at each wing and the
matrix correction are the complete sampled seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Short.Free (Fields)
open Selection.Return.Local (Level Projection)
open Selection.Return.Local.Response (Moves)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Magnetic.Recovery (Values pair exteriorRead)
open Flow.Mark (Book)
open Flow.Joint.Density (row localRead Gauged read Moved)
open Flow.Joint.Change (power array)
open scoped Matrix Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Neutral s)
    {α : ℝ} (U : Fields a α) {n M : ℕ} (hn : n ≤ M)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Family → ℝ}
    {η : Wide} (h : Slot.Room F (1/3) η (F.ratio.val^3))
    (G : F.Solvable τ N r o V) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M))

local notation "J" => Jet ℂ n
local notation "ξ₁" => velocity a ψ
local notation "P₁" => exteriorRead hn φ h.fit.one h.upper η o x

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

open UniqueCFT.Rigidity.Profile (Vector)
open Insertion.Tree
open Insertion.Tree.Route (Test Adjacent)
open Magnetic.Germ (specialize)
open Insertion.Weak (Approach)
open Flow.Room (Proper Housed)
open Flow.Joint.Density (seamAt)

variable {p w U hn φ ψ h G x W}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Family → MvPowerSeries (Fin r) ℝ}
    {t : Station p w U hn φ ψ h G x W}
    (ht : t.Printed D X)
    {K : ℕ → Vector → Route.Test n} {C : ℕ → Vector → Matrix κ κ (Jet ℂ n)} {H : Route.Test n}

local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ ξ₁
local notation "A₀" => Flow.Joint.Density.result a.drift M (π₁) (T₁) η x
local notation "U₁" => U.read (M+1) (Selection.Return.Local.Pair.jetRead a (M+1) ψ)
local notation "D₁" => Matrix.of (fun i j => -Jet.dot n (specialize ψ (Book.entry D i j)))
local notation "r₁" => (fun l y => Route.sample t.sheet.book t.sheet.form (K l y) t.sheet.dual (C l y) y F)
local notation "R₁" => (fun l y => Template.read t.sheet.form (K l y))

variable (hK : ∀ z, Approach Set.univ (fun l y => K l y z) (H z))
    (hC : ∀ i j, Approach Set.univ (fun l y => C l y i j) (-Jet.dot n (specialize ψ (Book.entry D i j))))
    (ha : Route.Adjacent (U.read (M+1) (Selection.Return.Local.Pair.jetRead a (M+1) ψ)) t.sheet.form H)

open Flow.Joint.Density (wing)
open Motor (capped)
open Insertion.Tree.Route (hit)

local notation "s₀" => (fun v m => markSphere F.ratio v m)
local notation "f₀" => (fun v m k i => capped F k i (wing F v m k))

variable [Nonempty κ] (t)

include hC in
theorem Station.correction
    (hs : ∀ v, Proper F v → ∀ m, IsMark v m → ∀ k i,
      Approach {y | hit y (s₀ v m) = !k}
        (fun l y => (R₁ l y).root (r₁ l y (f₀ v m k i)))
        (A₀ (G.motor.side k i) (wing F v m k)))
    (hl : ∀ q, A₀ G.motor.linkRow q = Chain.clamp F (D₁) q)
    (v : Family) (hv : Proper F v) (m : ℕ) (hm : IsMark v m) :
    Approach Set.univ (fun l y => (R₁ l y).edge (r₁ l y v) (s₀ v m))
      (A₀ (seamAt G.motor m) v) := by
  let Z := Flow.Joint.Density.word a.drift M (π₁) o η x
  have hZ : t.sheet.book.Printed t.sheet.form t.sheet.dual F Z := by
    have hp := t.sheet.printed
    simp only [t.rate,inv_one,one_pow,one_smul] at hp
    exact hp
  have hd (q) : (π₁) (read o η x a.drift M G.motor.link' q) =
      Chain.clamp F (Book.entry t.sheet.dual) q := t.clamp q
  rw [Flow.Joint.Density.seam a.drift M (π₁) (T₁) G.motor t.sheet.analytic t.base
    t.ample.ample h.fit v hv hm]
  simp only [hd,hl]
  exact Chain.edge_limit (K := K)
    (B := fun k i => A₀ (G.motor.side k i) (wing F v m k))
    t.sheet.book t.sheet.form t.sheet.dual h.fit t.sheet.eq hZ t.sheet.placement hv hm hC
    (hs v hv m hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
