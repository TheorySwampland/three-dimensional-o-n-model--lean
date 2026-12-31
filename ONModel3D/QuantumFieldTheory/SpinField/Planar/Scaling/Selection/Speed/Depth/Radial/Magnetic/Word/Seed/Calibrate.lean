module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Reading

/-! Use the same raw one-charge column in the numerator and every
independent reference pair. The sole prediction error concerns the
unconditioned numerator of a fixed separated family. -/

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
open Profile (Realizes Tracks arcMap)
open WordJet (Direction)
open UniqueCFT.Rigidity.Arc (complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
variable {a} {x : Cloud q} {c : Fin q → Fin 2}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}

def source (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) :=
  subst a.inverse ∘ Letter.Center.Test.words v.estimates s.dynamics.Q

def weight (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (ρ : R →+* Direction) (t u : R) (j : ℕ) : Direction :=
  ρ u * ρ (unit a t)^j

theorem weight_pos (h : Prepared a V p t α) (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    {u : MvPowerSeries (Fin r) ℝ} (hu : 0 < constantCoeff u) (j : ℕ) :
    0 < PowerSeries.constantCoeff (weight a ρ t u j) := by
  rw [weight,map_mul,map_pow,← PowerSeries.coeff_zero_eq_constantCoeff_apply,hr.initial ha]
  exact mul_pos hu (pow_pos (unit_pos h hr ha) _)

def Matches (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (V : Spectrum s 3) (p : Letter.Period.Magnetic.Short.Spin.Seed v)
    (x : Cloud q) (c : Fin q → Fin 2) (u : Fin q → R) (z : R) :=
  (∏ i, Profile.reduce a.drift M (u i)) *
      Letter.Period.Separated.project a.drift M (kernel a M (label V p ∘ c) (region x)) =
    Profile.reduce a.drift M z

theorem scaled (h : Prepared a V p t α) (hα : Δ < α)
    (hx : Function.Injective x) (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ n ≤ M, PowerSeries.coeff n (φ (complexSeries _ (a.drift i))) = 0)
    {z : MvPowerSeries (Fin r) ℝ} {u : Fin q → MvPowerSeries (Fin r) ℝ}
    (hz : Matches a M V p x c u z) :
    Tracks atTop M (fun j => (∏ i, weight a ρ t (u i) j) *
      ρ (actual a p c (sites (snap m j x)))) (arcMap φ z) := by
  obtain ⟨y,hy⟩ := exists_limit h hα hx c
  have he : Profile.reduce a.drift M ((∏ i, u i) * y) = Profile.reduce a.drift M z := by
    rw [map_mul,map_prod,show Profile.reduce a.drift M y =
      Letter.Period.Separated.project a.drift M (read a.drift M y) from rfl,(hy M).1]
    exact hz
  have hc : Tracks atTop M (fun _ : ℕ => ρ (∏ i, u i)) (arcMap φ (∏ i, u i)) := by
    intro n _
    rw [← hr _,Profile.extend_coeff]
    exact tendsto_const_nhds
  intro n hn
  rw [← Selection.Linear.same_coeff (Profile.reduce_eq ha hk he) hn,map_mul]
  simpa only [weight,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    map_prod,mul_assoc] using (hc.mul ((hy M).2 hr ha hk)) n hn

variable {u : Fin q → MvPowerSeries (Fin r) ℝ} {z : MvPowerSeries (Fin r) ℝ}

theorem pair (h : Prepared a V p t α) (hα : Δ < α)
    (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ n ≤ M, PowerSeries.coeff n (φ (complexSeries _ (a.drift i))) = 0)
    {P : Cloud 2} (hP : Function.Injective P)
    {U : MvPowerSeries (Fin r) ℝ}
    (hz : Matches a M V p P (fun _ => 0) (fun _ => U) 1) :
    Tracks atTop M (fun j => (weight a ρ t U j * weight a ρ t U j) *
      ρ (actual a p (fun _ => 0 : Fin 2 → Fin 2) (sites (snap m j P)))) (1*1) := by
  simpa only [prod_const,card_univ,Fintype.card_fin,sq,map_one,one_mul] using
    scaled M h hα hP hr ha hk hz

def Released (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (p : Letter.Period.Magnetic.Short.Spin.Seed v)
    (ρ : R →+* Direction) (M : ℕ) (t : R) (x : Cloud q) (c : Fin q → Fin 2) (u : Fin q → R)
    (T : ℕ → Profile.Panel A) : Prop :=
  ∀ n ≤ M, Tendsto (fun j => PowerSeries.coeff n ((∏ i, weight a ρ t (u i) j) *
    ((T j).prediction ρ (source a) - ρ (actual a p c (sites (snap m j x)))))) atTop (𝓝 0)

theorem calibrated (h : Prepared a V p t α) (hα : Δ < α)
    (hx : Function.Injective x) (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ n ≤ M, PowerSeries.coeff n (φ (complexSeries _ (a.drift i))) = 0)
    (hu : ∀ i, 0 < constantCoeff (u i)) (hz : Matches a M V p x c u z)
    {P : Fin q → Cloud 2} (hP : ∀ i, Function.Injective (P i))
    (hp : ∀ i, Matches a M V p (P i) (fun _ => 0) (fun _ => u i) 1)
    {T : ℕ → Profile.Panel A}
    (e : ∀ j, Fin q ≃ ↥(T j).legs)
    (hpos : ∀ᶠ j in atTop, (T j).Positive ((T j).mass (source a)))
    (hpair : ∀ i, ∀ᶠ j in atTop,
      (T j).response ρ (source a) ((T j).pair (e j i).val) =
        ρ (actual a p (fun _ => 0 : Fin 2 → Fin 2) (sites (snap m j (P i)))))
    (he : Released a p ρ M t x c u T) :
    Profile.Reaches (source a) φ M T (arcMap φ z) := by
  suffices hs : Tracks atTop M (fun j =>
      (∏ i, weight a ρ t (u i) j) * (T j).prediction ρ (source a)) (arcMap φ z) by
    have hc := Profile.reaches (V := fun _ => 1) (w := fun i j => weight a ρ t (u i) j)
      hr ha hpos e (fun i => .of_forall fun j => weight_pos h hr ha (hu i) j)
      (fun _ => ⟨1,zero_lt_one,by simp⟩) hs (fun i => (pair M h hα hr ha hk (hP i) (hp i)).replace
        ((hpair i).mono fun j hj => by dsimp only; rw [hj]))
    simpa using hc
  intro n hn
  have ht := (Complex.continuous_ofReal.tendsto _).comp (he n hn)
  rw [Complex.ofReal_zero] at ht
  have hh := ht.add (scaled M h hα hx hr ha hk hz n hn)
  rw [zero_add] at hh
  refine hh.congr fun j => ?_
  simp only [Function.comp_apply,mul_sub,map_sub,Complex.ofReal_sub,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
