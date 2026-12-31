module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Series
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! The full raw marker word converges along the selected arc after
multiplication by the same inverse eigenvalue in every slot. The column
limit can be supplied by any representative of the stationary kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

section

open Module WordJet Filter
open Selection.Return.Local.Response (Settles)
open UniqueCFT.Rigidity.Arc (complexSeries QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_surjective)
open Profile
open scoped Topology

variable {ι : Type} {F : ι → MvPowerSeries ι ℝ} {a : Terminal.Arc ι}
    {ρ : MvPowerSeries ι ℝ →+* Direction} {k : ℕ}

theorem coordinate (h : Realizes ρ a) (ha : IsLocalHom a)
    (hk : ∀ i, ∀ m ≤ k, PowerSeries.coeff m (a (complexSeries ι (F i))) = 0)
    (n : ℕ) (hn : n ≤ k) :
    ∃ L : Dual ℝ (QuotientRing ι F k), ∀ p, L (read F k p) = PowerSeries.coeff n (ρ p) := by
  obtain ⟨L,hL⟩ := (read F k).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (read_surjective F k))
  let g : MvPowerSeries ι ℝ →ₐ[ℝ] Direction :=
    { ρ with commutes' := fun x => h.constant x }
  refine ⟨(PowerSeries.coeff n).comp (g.toLinearMap.comp L),fun p => ?_⟩
  have he : read F k (L (read F k p)) = read F k p :=
    DFunLike.congr_fun hL (read F k p)
  have hh := Selection.Linear.same_coeff
    (reduce_eq ha hk (congrArg (Letter.Period.Separated.project F k) he)) hn
  rw [← h _,← h _,extend_coeff,extend_coeff] at hh
  exact Complex.ofReal_injective hh

theorem project (h : Realizes ρ a) (ha : IsLocalHom a)
    (hk : ∀ i, ∀ m ≤ k, PowerSeries.coeff m (a (complexSeries ι (F i))) = 0)
    {u : ℕ → MvPowerSeries ι ℝ} {z : MvPowerSeries ι ℝ}
    (hu : Settles (fun j => read F k (u j)) (read F k z)) :
    Tracks atTop k (fun j => ρ (u j)) (arcMap a z) := by
  intro n hn
  obtain ⟨L,hL⟩ := coordinate h ha hk n hn
  have ht := hu L
  simp only [hL] at ht
  rw [← h _,extend_coeff]
  exact (Complex.continuous_ofReal.tendsto _).comp ht

end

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

open Profile (Realizes Tracks arcMap)
open WordJet (Direction)
open UniqueCFT.Rigidity.Arc (complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

def actual (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (p : Letter.Period.Magnetic.Short.Spin.Seed v)
    (c : Fin q → Fin 2) (y : Fin q → Site) : R :=
  subst a.inverse (reading s.dynamics.Q
    (groupedSeries s (indices q) (fun i => embed (p.test (c i))) y))

def unit (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (t : R) : R :=
  subst a.inverse (t⁻¹)

variable {a} {x : Cloud q} {c : Fin q → Fin 2}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}

theorem unit_pos (h : Prepared a V p t α) (hr : Realizes ρ φ) (ha : IsLocalHom φ) :
    0 < PowerSeries.constantCoeff (ρ (unit a t)) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hr.initial ha,unit,
    Letter.Period.subst_constant a.centered,constantCoeff_inv,h.base]
  exact inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_two.trans v.wide) _)

theorem reading_limit (h : Prepared a V p t α) (hα : Δ < α)
    (hx : Function.Injective x) (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ n ≤ M, PowerSeries.coeff n (φ (complexSeries _ (a.drift i))) = 0)
    {z : MvPowerSeries (Fin r) ℝ}
    (hz : read a.drift M z = kernel a M (label V p ∘ c) (region x)) :
    Tracks atTop M (fun j => (ρ (unit a t)^j)^q * ρ (actual a p c (sites (snap m j x))))
      (arcMap φ z) := by
  let g (j : ℕ) := (unit a t ^ j)^q * actual a p c (sites (snap m j x))
  have hg : Response.Settles (fun j => read a.drift M (g j)) (read a.drift M z) := by
    rw [hz]
    intro L
    refine (magnetic M h hα hx c L).congr fun j => ?_
    dsimp only
    rw [show g j = _ from (rfl : g j = (unit a t ^ j)^q *
      actual a p c (sites (snap m j x))),map_mul (read a.drift M),map_pow (read a.drift M),map_pow (read a.drift M),pow_right_comm _ j q]
    unfold unit actual Product.joint Product.observation
    rw [StationaryCoordinates.eval,Letter.Period.atRoot_apply,Letter.Period.atRoot_apply]
  simpa only [g,map_mul,map_pow] using project hr ha hk hg

theorem exists_limit (h : Prepared a V p t α) (hα : Δ < α)
    (hx : Function.Injective x) (c : Fin q → Fin 2) :
    ∃ z : R, ∀ M, read a.drift M z = kernel a M (label V p ∘ c) (region x) ∧
      ∀ {ρ : R →+* Direction} {φ : Terminal.Arc (Fin r)}, Realizes ρ φ → IsLocalHom φ →
      (∀ i, ∀ n ≤ M, PowerSeries.coeff n (φ (complexSeries _ (a.drift i))) = 0) →
        Tracks atTop M (fun j => (ρ (unit a t)^j)^q * ρ (actual a p c (sites (snap m j x))))
          (arcMap φ z) := by
  obtain ⟨z,hz⟩ := Letter.Period.Magnetic.Short.kernel_series a h.available (label V p ∘ c) hx
  refine ⟨subst a.inverse z,fun m => ?_⟩
  have he : read a.drift m (subst a.inverse z) = kernel a m (label V p ∘ c) (region x) :=
    (Letter.Period.atRoot_apply a.centered m z).symm.trans (hz m)
  exact ⟨he,fun hr ha hk => reading_limit m h hα hx hr ha hk he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
