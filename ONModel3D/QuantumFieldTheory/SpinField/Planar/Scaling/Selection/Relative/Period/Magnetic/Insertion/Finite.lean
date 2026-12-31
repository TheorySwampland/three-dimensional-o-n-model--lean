module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Cut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The grid response and the compact contact estimate determine the finite part at each separated configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Ward (approximation approximation_continuous)

set_option maxHeartbeats 1800000 in
theorem finite (hp : Prepared a V f t α) (hΔ : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g) {x₀ : Vector} (hx₀ : x₀ ≠ 0) (hpair : Nonzero a M V f x₀)
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n} (hu : Moves a M w ψ u)
    (hn : n+1 ≤ M) (hφ : Laws p w V f t (lower a M ψ)) :
    ∃ C : ℕ → Jet ℂ n, ∀ (q : ℕ) (x : Region (q+2)), x ∈ separated (q+2) →
      ∀ k : Fin (q+2) → Fin 2, Value
        (fun d => integral Y ψ u x k (b⁻¹^d) + (q+2) • (C d *
          Pair.jetRead a M (lower a M ψ) (Smooth.kernel a M (label V f ∘ k) x)))
        (RealJet.dot n (ψ (Smooth.kernel a M (label V f ∘ k) x))) := by
  have h := hp.available
  have hχ := radialCut_cutoff
  have hs := radial_round v
  have hs' : Symmetric v radialCut := by simpa only [one_smul] using hs 1
  obtain ⟨γ,hγ⟩ := exists_slope p hu h hν hS hf hQ hχ hs'
  obtain ⟨δ,hδ⟩ := Axis.near_slope V f hu h (hp.lower.trans hp.upper) hp.full hν hS hf hQ hχ
  obtain ⟨J,hJ,hstep⟩ := exists_shell p hu hp hν hS hf hQ hχ hδ
  have hN := Pair.conformal_arc a M p w h hν hS hf hQ
    (Response.conformal_zero a M p w h (Plane.Vertex.joint v.system hν hS hf hQ)) n
      (by omega) (lower a M ψ)
  have hE := leg_flux p hu h hν hS hf hQ hχ hs hγ V (hN 0) (hN.more p w 0)
  obtain ⟨S₁,hM⟩ := spin_flux p hu hp hχ hJ (more p w hφ 0) (hφ 0) hx₀ (Pi.single 0 1)
    (spin r n (Pi.single 0 1)) (pair_unit p w (lower a M ψ) hpair)
  have hG (d) := legFlux_power V hu h hχ hγ d
  let L := labels p w (label V f)
  let I := fun s => both (legFlux p w u ψ V h radialCut s) (scalarAction (J s))
  let G := fun d => block (slotMatrix w ψ γ d) (motion ψ t δ d)
  have hI (d : ℕ) : I (logRadius b⁻¹ d) = matrix fun j i => G d j i - block γ δ j i := by
    dsimp only [I,G]
    rw [hG,hstep,flux_matrix]
  have hb := Smooth.base_one v
  refine ⟨fun d => J (logRadius b⁻¹ d) + δ,fun q x hx k => ?_⟩
  have hsep : (separation (Fin (q+2))).region = separated (q+2) := region_separated

  let c (i : Fin (q+2)) := color r (n+1) (k i)
  have hg := grid p L (fun _ => rfl) hI hu h hχ
    (fun i _ hy t₀ l => resonance p hu hp hν hS hf hQ hχ hγ hδ i hy t₀ l) c
  have hreg := restrict_regular (projection r n) (regular_extra a M L (lower a M ψ) h (q := q+2))
  have htail := projected_tail (rate_nilpotent w (lower a M ψ)) (pad r n) (left r n)
    (fun x => (both_pad _ (spinRate (lower a M ψ) t) x).symm) (more p w hφ q)
    (fun _ hy => extra_joint L (lower a M ψ) h hy)
  have hr : b⁻¹ ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans hb),inv_lt_one_of_one_lt₀ hb⟩
  have hp₀ := hg.part (by exact_mod_cast v.wide.le) (separation _).region_open
    (fun y hy => ((jetDot n).continuous.continuousAt.comp
      ((smooth a M L ψ h c).continuousOn.continuousAt (Smooth.open_separated.mem_nhds (hsep ▸ hy)))).continuousWithinAt)
    (fun U hU hd => approximation_continuous
      (fun y hy => joint_at a M L (lower a M ψ) h (hsep ▸ hy)) hreg htail hχ hr U hU hd c)
    (fun U hU hd => by
      have hc i := Mixed.leg_contact p hu hp hΔ hν hS hf hQ hχ Ward.radialCut_test hs hγ
        hE hJ hM hU (hsep ▸ hd) (Mixed.project r n ∘ c) i
      obtain ⟨l,hl,F,hF⟩ := Ward.Contact.limit hc (connection (block γ δ)) hU hd hreg htail hχ hr
      exact ⟨F,l,hl,hF⟩)
    (T := {x}) isCompact_singleton (Set.singleton_subset_iff.mpr (hsep.symm ▸ hx))
  obtain ⟨l,hl,hL⟩ := hp₀
  have hh := hL.tendsto_at (Set.mem_singleton x)
  have hb₁ (N : ℕ) (φ : B →ₐ[ℝ] RealJet N) :
      mixed a M L φ (q+2) x (fun i => color r N (k i)) =
        Pair.jetRead a M φ (Smooth.kernel a M (label V f ∘ k) x) := by
    rw [show (fun i => color r N (k i)) = (fun i => spin r N (Pi.single (k i) 1)) from rfl,
      Mixed.magnetic p w V f φ x k (fun _ => 1),prod_const_one,one_mul]
  simp only [I,c,Insertion.term,hb₁] at hh
  exact ⟨l,hl,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
