module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Exterior

/-! Measure the snapped points in a common finite region using the tagged alphabet of the physical seed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (entry)
open Speed.Depth.Radial.Magnetic.Word.Seed (physical mark shifted above remainder)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances)
open MeasureTheory

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)


def extentOf (y : Fin q → Site) : Finset Site := univ.image y

def ticket (y : Fin q → Site) (i : Fin q) : ↥(extentOf y) :=
  ⟨y i,mem_image_of_mem _ (mem_univ _)⟩

def tags (v : Model Q Δ m (A × Tag.Bits)) (c : Fin q → Fin 2) (y : Fin q → Site)
    (z : ↥(extentOf y) → A × Tag.Bits) : ℝ :=
  ∏ i, mark v (c i) (z (ticket y i))

variable {law : Letter.Pattern (A × Tag.Bits) → Jet ℂ n}
    (hl : ∀ t, jetRead a M (lower a M ψ)
      (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = law t)
    {φ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits φ)
    (hp : 0 < entry v.system v.W 0 0)
    {t : MvPowerSeries (Fin r) ℝ} {α : ℝ} {ψ u}
local notation "Φ" => jetRead a M (lower a M ψ)

include hl in
theorem marked (ht : Prepared a V (physical v h hp) t α)
    (hu : Moves a M w ψ u) (hα : Δ < α)
    {G : Fin r → (↥(box N) → A × Tag.Bits) → R} (hs : Seeded a M w V N G)
    (hx : Function.Injective (origin x)) (c : Fin q → Fin 2)
    (L : Dual ℝ (Jet ℂ n)) :
    Tendsto (fun d => L (Φ (price a M t q)^d * test (tags v c (sites (snap m d x)))
      (insertAt law (combine a M ψ u G) 0))) atTop
      (𝓝 (L (∑ j, u j * Φ (kernel a M
        (Fin.cons (Smooth.neutral p w j) (label V (physical v h hp) ∘ c))
        (region (origin x)))))) := by
  refine probe w ψ u p hl ht.available ht.base
    (P := label V (physical v h hp) ∘ c)
    (fun i => advances a M V _ ht.available (ht.lower.trans ht.upper)
      (a.eval M t) (c i) (ht.step M (c i))) hu hα ht.upper hs hx
    (Smooth.batch_above a M V (label V (physical v h hp) ∘ c) 0)
    (fun i => (physical v h hp).test (c i)) (fun i => above M ht (c i))
    (fun i => remainder M ht (c i)) (fun d => tags v c (sites (snap m d x))) ?_ L
  intro d
  filter_upwards [ae_all_iff.mpr fun i => Speed.Depth.Radial.Magnetic.Word.Seed.shifted h hp (c i)
    (sites (snap m d x) i)] with ω hω
  exact Finset.prod_congr rfl fun i _ => (hω i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
