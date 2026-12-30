module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Tail.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Equation
public import UniqueCFT.Analysis.Rigidity.Ward.Ascent
public import UniqueCFT.Analysis.Rigidity.Ward.RadialBoundary

/-! The conformal Ward law of all neutral correlations passes from one order of an arc to
the next. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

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

attribute [local instance] jetGroup jetSpace jetComplete

open UniqueCFT.Rigidity.Profile (Vector separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw logRadius)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated neutral)

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)

/-- The Ward law of all correlations of neutral labels along one arc. -/
def Conformal (p : Projection z) (w : Letter.Period.Neutral s) {N : ℕ}
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) : Prop :=
  ∀ q : ℕ, WardLaw (ι := Fin (q+2)) (rate a M w φ) (arcKernel a M p w φ (q+2))

theorem Conformal.more {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n} (h : Conformal p w φ) (q : ℕ) :
    WardLaw (rate a M w φ) (moreKernel a M p w φ (q+2)) := by
  have h₁ : WardLaw (rate a M w φ) (arcKernel a M p w φ (q+2+1)) := h (q+1)
  exact relabel_ward (finSuccEquiv (q+2)) h₁

theorem jet_separate {x y : Jet ℂ (n+1)} (hp : Jet.project n x = Jet.project n y) (hd : Jet.dot n x = Jet.dot n y) :
    x = y := by
  apply sub_eq_zero.mp
  refine Jet.constant_dot ?_ (by rw [map_sub,hd,sub_self])
  have h₁ : Jet.constant ℂ n (Jet.project n (x-y)) = 0 := by rw [map_sub,hp,sub_self,map_zero]
  rwa [Jet.project,Jet.constant_truncate] at h₁

theorem conformal_step (h : Available s) {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f)
    (hn : n+1 ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (hφ : Conformal p w (lower a M ψ)) : Conformal p w ψ := by
  intro q
  have hχ := radialCut_cutoff
  have hs := radial_round v
  have hs' : Symmetric v radialCut := by simpa only [one_smul] using hs 1
  obtain ⟨V⟩ := h.2 3 le_rfl
  obtain ⟨u,hu⟩ := exists_moves a M w hν hS hf hQ he h hn ψ
  obtain ⟨γ,hγ⟩ := exists_slope p hu h hν hS hf hQ hχ hs'
  have hk₂ : WardLaw (rate a M w (lower a M ψ)) (arcKernel a M p w (lower a M ψ) 2) := hφ 0
  have hk₃ : WardLaw (rate a M w (lower a M ψ)) (moreKernel a M p w (lower a M ψ) 2) := hφ.more p w 0
  have hF := leg_flux p hu h hν hS hf hQ hχ hs hγ V hk₂ hk₃
  have hb := Smooth.base_one v
  have hJ := fun d => legFlux_power V hu h hχ hγ d
  have hsep : (separation (Fin (q+2))).region = separated (q+2) := region_separated
  refine hF.ascent («b» := width m) (r := b⁻¹) (p := columnProject r n) (Q := columnSlope r n γ)
    (π := LinearMap.toContinuousLinearMap ((Jet.project n).toLinearMap.restrictScalars ℝ))
    (δ := jetDot n) (w := u) (χ := radialCut) (G := arcKernel a M p w (lower a M ψ) (q+2))
    (K := moreKernel a M p w (lower a M ψ) (q+2)) (rate_project w ψ) (fun c => leg_commutes hF (hJ 1) c)
    (fun x y hp hd => jet_separate hp hd) (fun x _ c => arc_project a M p w ψ x c) (fun x hx c => ?_)
    (hφ q) (fun x hx => arc_joint a M p w (lower a M ψ) h (hsep ▸ hx)) (hφ.more p w q)
    (fun x _ => more_slots a M p w (lower a M ψ) x) (more_regular a M p w (lower a M ψ) h)
    (conformal_tail (rate_nilpotent w (lower a M ψ)) (hφ.more p w q)
      fun x hx => more_joint p (lower a M ψ) h hx) hχ
    ⟨inv_pos.mpr (zero_lt_one.trans hb),inv_lt_one_of_one_lt₀ hb⟩ (velocity_rate hu)
    (by exact_mod_cast v.wide.le) (fun c => arc_grid p hu h hν hS hf hQ hχ hγ hJ c)
    (fun K hK hd c i => leg_contact p hu h hν hS hf hQ hχ UniqueCFT.Rigidity.Ward.radialCut_test hs hγ V hF
      hK (hsep ▸ hd) c i)
  exact ((arc_smooth a M p w ψ h c).differentiableOn (by simp)).differentiableAt
    (Smooth.open_separated.mem_nhds (hsep ▸ hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
