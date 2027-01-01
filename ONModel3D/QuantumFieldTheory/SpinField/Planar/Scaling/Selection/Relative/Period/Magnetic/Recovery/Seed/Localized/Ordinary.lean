module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Charge
import Mathlib.Tactic.Linarith

/-! The measured primary magnet reads the same two-point normalization before expanding the central column. The identity holds for any separated cloud. -/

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



open Speed.Depth.Radial.Magnetic.Word.Seed (actual raw magnetic)
open Speed.Depth.Radial.Magnetic.Word.Profile (scalar)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open Letter.Period.Magnetic.Short.Free (Fields)
variable {law : Letter.Pattern (A × Tag.Bits) → Jet ℂ n}
    {φ₀ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits φ₀)
    (hp : 0 < entry v.system v.W 0 0)
    {α : ℝ} (W : Fields a α) (hw : W.seed = physical v h hp)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] Jet ℂ n)
    (hl : ∀ t, φ (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = law t)

include hw hl in
theorem ordinary_test (c : Fin q → Fin 2) (y : Fin q → Site) :
    test (tags v c y) law =
      φ (Product.joint a M (fun i => embed (W.seed.test (c i))) y) := by
  have hr := Speed.Depth.Radial.Magnetic.Word.Seed.raw a h hp c y (tags v c y) (fun _ => rfl)
  rw [← hw] at hr
  have he := congrArg (fun z => φ (read a.drift M z)) hr
  change _ = φ (read a.drift M (actual a W.seed c y)) at he
  refine Eq.trans ?_ (he.trans ?_)
  · simp only [test,Speed.Depth.Radial.Magnetic.Word.Profile.scalar,map_sum,map_mul,AlgHom.commutes]
    refine sum_congr rfl fun z _ => congrArg (_ * ·) ?_
    rw [← hl,StationaryCoordinates.eval,Letter.Period.atRoot_apply]
    rfl
  unfold actual Product.joint Product.observation
  rw [StationaryCoordinates.eval,Letter.Period.atRoot_apply]

include hw hl in
theorem ordinary_limit (ha : Δ < α) (hx : Function.Injective x) (c : Fin q → Fin 2)
    (L : Dual ℝ (Jet ℂ n)) :
    Tendsto (fun i => L ((φ (a.eval M (W.ratio⁻¹))^i)^q *
      test (tags v c (sites (snap m i x))) law)) atTop
      (𝓝 (L (φ (Smooth.kernel a M (label W.spectrum W.seed ∘ c) (region x))))) := by
  refine (Speed.Depth.Radial.Magnetic.Word.Seed.magnetic M W.prepared ha hx c (L.comp φ.toLinearMap)).congr fun i => ?_
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,ordinary_test h hp W hw φ hl,
    map_mul φ,map_pow φ,pow_right_comm _ i q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
