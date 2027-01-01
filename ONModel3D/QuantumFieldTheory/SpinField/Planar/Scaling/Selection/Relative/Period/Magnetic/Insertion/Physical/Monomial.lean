module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Uncorrected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Correct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.ExtensionSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Subtraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Shut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Printed
/-! Identify all separated monomial limits, and handle repeated locations by the zero convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Short.Free (Fields)
open Selection.Return.Local (Level Projection)
open Selection.Return.Local.Response (Moves lower)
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


variable {p w U hn φ ψ h G x W}

namespace Station

variable (b : Station p w U hn φ ψ h G x W)


local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1) (lower a (M+1) ψ)
local notation "φ₁" => Selection.Return.Local.Pair.jetRead a M φ
local notation "χ" => (Φ) ∘ U.charge (M+1)
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "D₁" => b.sheet.dual
local notation "R₁" => Flow.Joint.Density.word a.drift M (π₁) o η x
open Flow.Mark (Space)
open Letter.Period.Magnetic.Germ (specialize)

open Flow.Joint.Density (Closes Refines)
open Flow.Room (Terminal focus)
open Letter.Period.Magnetic.Axis.Mixed (Laws)
variable (d : Matrix κ κ (Jet ℂ n))
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a (M+1) ψ))
local notation "H₁" => Chain.scaled b.sheet.book F₁ b.sheet.dual d (Chain.pulse K₁) F
local notation "I₁" => Chain.field b.sheet.book F₁ b.sheet.dual d (Chain.pulse K₁) F
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ ξ₁

open Flow.Joint.Density (ContactData RemoteData)
open Flow.Joint.Density.Annulus (Total total remote far outer socket)
open UniqueCFT.Rigidity.Profile (Vector)
open Module
open QFTInfra.Foundation (radius)
open Letter.Period.Magnetic.Short (locations)
open Flow.Mark (Interior)
open Flow.Room (ClearAt Enclosure)
local notation "C₀" => Flow.Joint.Density.Annulus.close
local notation "T₀" => Flow.Joint.Density.Annulus.plain
local notation "B₀" => (χ) F.ratio.val
local notation "e₀" => (χ) (Subtype.val (F.finer N.soft))
variable {θ : Vector → Jet ℂ n}
    (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ (velocity a ψ) θ)
local notation "m₀" => total (band 0 F.ratio.val⁻¹ 1) θ

open Flow.Joint.Density (Sums halo)
open Flow.Room (Proper Housed Pane)
open Flow.Mark (moment)
open Weak (Approach)
local notation "A₀" => Flow.Joint.Density.result a.drift M (π₁) (T₁) η x
local notation "M₀" => G.motor
local notation "q₀" => (χ) F.ratio.val
variable {δ : Jet ℂ n}

open Filter MeasureTheory
open scoped Topology
open Selection.Return.Local.Response (jetGroup jetSpace jetComplete)
attribute [local instance] jetGroup jetSpace jetComplete
open Flow.Mark (word)
local notation "X₀" => row (π₁) (T₁) (Flow.Joint.Density.read o η x a.drift M G.motor.drift)
local notation "S₁" => Clip.width F N
local notation "Y₀" => (fun (c : ℕ → J) j y => Clip.test (Clip.charge F N j y) (F₁)
  (Chain.pulse K₁ y) (c j))
local notation "E₀" => (fun v j => ∫ y, clipped p w U ψ ξ₁ v (S₁ j) y)
local notation "B₁" => (fun j => (1/2:ℝ) • pairTest p w U ψ ξ₁ (S₁ j))
local notation "L₀" => Flow.Joint.Density.Actual.Aligned F N (F₁) I₁ (e₀) m₀ δ
variable {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}

open Insertion.Tree.Route (Adjacent)
local notation "Φ₀" => Selection.Return.Local.Pair.jetRead a (M+1) ψ
local notation "U₁" => U.read (M+1) Φ₀
local notation "H₀" => Clip.derivative (U₁)
local notation "f₀" => (fun j : ℕ => j • m₀ + δ + X₀)
variable [Nonempty κ]

omit [Nonempty κ] in
include b in
theorem adjacent : Adjacent (U₁) b.sheet.form (H₀) := by
  rw [b.lower_form]
  refine ⟨fun v => ?_,Clip.derivative_word _⟩
  have hi : specialize ψ (moment U.form v) = moment (U₁) v :=
    (U.aligned (M+1) Φ₀).moment v
  have hj : Jet.project n (specialize ψ (moment U.form v)) = moment (F₁) v :=
    (U.aligned (M+1) Φ).moment v
  exact hj.symm.trans (congrArg (Jet.project n) hi)

omit [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem singular_word {v : Family} (hv : Plain v) (hs : ¬ Function.Injective (locations v))
    (c : ℕ → J) : Approach Set.univ (fun j y => Y₀ c j y (word J v)) (H₀ (word J v)) := by
  have hh : moment (U₁) v = 0 := by
    rw [Fields.read,Short.Free.functional_word,Short.Free.value,ite_eq_right hs]
  have ht : moment (F₁) v = 0 := by
    rw [Fields.read,Short.Free.functional_word,Short.Free.value,ite_eq_right hs]
  rw [Clip.derivative_word]
  change Approach _ _ (Jet.dot n (moment (U₁) v))
  rw [hh,map_zero]
  refine Approach.zero.congr (Eventually.of_forall fun j => Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Clip.test_word _ _ _ _ hv,Clip.coefficient,
    Chain.pulse_leaf K₁ (fun {_ _} h => Recovery.Local.Word.exchange p w U ψ ξ₁ h) y hv,
    ite_eq_right (show ¬Chain.Apart y v from fun h => hs h.1)]
  unfold moment at ht
  rw [ht,mul_zero,mul_zero,add_zero]

include hl hθ in
theorem live_word (ha : L₀) (hd : Δ < 1) (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (hS : IsRawField S₀) (hg : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g)
    {v : Family} (hv : Interior v) :
    Approach Set.univ (fun j y => Y₀ f₀ j y (word J v)) (H₀ (word J v)) := by
  have hi : specialize ψ (moment U.form v) = moment (U₁) v :=
    (U.aligned (M+1) Φ₀).moment v
  have hj : Jet.project n (specialize ψ (moment U.form v)) = moment (F₁) v :=
    (U.aligned (M+1) Φ).moment v
  have hw := (hard_word p w U b.moves hd hν hS hg hQ (Nat.succ_le_succ hn) hv).comp
    (Clip.width_limit F N)
  change Tendsto (fun j => E₀ v j - halveBy (Jet.project n (specialize ψ (moment U.form v)))
    (v.1 • pairTest p w U ψ ξ₁ (S₁ j))) atTop (𝓝 (Jet.dot n (specialize ψ (moment U.form v)))) at hw
  rw [hj,hi] at hw
  have he := Clip.balanced_limit hw (b.drift_limit d hl hθ ha hd hν hS hg hQ)
  rw [Clip.derivative_word]
  refine (Weak.approach_iff (b.clipped_total hl hv f₀)).mpr fun μ => ?_
  exact (μ.toContinuousLinearMap.continuous.tendsto _).comp he

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
