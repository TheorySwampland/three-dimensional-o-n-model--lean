module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Reciprocal

/-! The Ward equation ascends simultaneously on every mixed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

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

local notation "Y" => labels p w (label V f)

def Laws (V : Spectrum s 3) (f : Seed v) (t : R) (φ : B →ₐ[ℝ] RealJet n) : Prop :=
  ∀ q, WardLaw (generator w t φ) (mixed a M (labels p w (label V f)) φ (q+2))

theorem more {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n} (h : Laws p w V f t φ)
    (q : ℕ) : WardLaw (generator w t φ) (extra a M Y φ (q+2)) := by
  have h₁ : WardLaw (generator w t φ) (mixed a M Y φ (q+2+1)) := h (q+1)
  exact relabel_ward (finSuccEquiv (q+2)) h₁

theorem magnetic (V : Spectrum s 3) (f : Seed v) (φ : B →ₐ[ℝ] RealJet n)
    (x : Region q) (k : Fin q → Fin 2) (y : Fin q → Jet ℂ n) :
    mixed a M (labels p w (label V f)) φ q x
        (fun i => spin r n (Pi.single (k i) (y i))) =
      (∏ i, y i) * Pair.jetRead a M φ (Smooth.kernel a M (label V f ∘ k) x) := by
  let l (i : Fin q) : Fin r ⊕ Fin 2 := .inr (k i)
  rw [mixed,sum_eq_single_of_mem l (mem_univ _)]
  · have h (i : Fin q) : spin r n (Pi.single (k i) (y i)) (l i) = y i :=
      Pi.single_eq_same _ _
    simp only [h]
    rfl
  intro j _ hj
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
  rw [prod_eq_zero (mem_univ i) ?_,zero_mul]
  cases he : j i with
  | inl l => rfl
  | inr u =>
    exact Pi.single_eq_of_ne (show u ≠ k i from fun hu => hi (he.trans (congrArg Sum.inr hu))) _

def Nonzero (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)
    (V : Spectrum s 3) (f : Seed v) (x : Vector) : Prop :=
  UniqueCFT.Rigidity.Arc.QuotientRing.residue a.drift M a.experiment.zero
    (Smooth.kernel a M (label V f ∘ fun _ : Fin 2 => 0) (pairAt x)) ≠ 0

theorem pair_unit (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    {x : Vector} (hx : Nonzero a M V f x) :
    let c := spin r n (Pi.single 0 1)
    IsUnit (mixed a M Y φ 2 (pairAt x) ![c,c]) := by
  intro c
  have h : ![c,c] = fun _ : Fin 2 => c := by funext i; fin_cases i <;> rfl
  rw [h,magnetic p w V f φ (pairAt x) (fun _ => 0) (fun _ => 1),prod_const_one,one_mul]
  rw [Jet.isUnit_iff]
  change Jet.constant ℂ n (φ _).val ≠ 0
  rw [Letter.Period.constant_project a.experiment.zero]
  exact Complex.ofReal_ne_zero.mpr hx

set_option maxHeartbeats 1800000 in
theorem advance (hp : Prepared a V f t α) (hΔ : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g) {x : Vector} (hx : x ≠ 0) (hpair : Nonzero a M V f x)
    (hn : n+1 ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (hφ : Laws p w V f t (lower a M ψ)) : Laws p w V f t ψ := by
  intro q
  have h := hp.available
  have hχ := radialCut_cutoff
  have hs := radial_round v
  have hs' : Symmetric v radialCut := by simpa only [one_smul] using hs 1
  obtain ⟨u,hu⟩ := exists_moves a M w hν hS hf hQ he h hn ψ
  obtain ⟨γ,hγ⟩ := exists_slope p hu h hν hS hf hQ hχ hs'
  obtain ⟨δ,hδ⟩ := Axis.near_slope V f hu h (hp.lower.trans hp.upper) hp.full hν hS hf hQ hχ
  obtain ⟨J,hJ,hstep⟩ := exists_shell p hu hp hν hS hf hQ hχ hδ
  have hN := Pair.conformal_arc a M p w h hν hS hf hQ
    (Response.conformal_zero a M p w h (Plane.Vertex.joint v.system hν hS hf hQ)) n
      (by omega) (lower a M ψ)
  have hE := leg_flux p hu h hν hS hf hQ hχ hs hγ V (hN 0) (hN.more p w 0)
  obtain ⟨S₁,hM⟩ := spin_flux p hu hp hχ hJ (more p w hφ 0) (hφ 0) hx (Pi.single 0 1)
    (spin r n (Pi.single 0 1)) (pair_unit p w (lower a M ψ) hpair)
  have hG (d) := legFlux_power V hu h hχ hγ d
  have hF := flux hE hM
  let T := spinRate (lower a M ψ) t
  let L := labels p w (label V f)
  let I := fun s => both (legFlux p w u ψ V h radialCut s) (scalarAction (J s))
  let G := fun d => block (slotMatrix w ψ γ d) (motion ψ t δ d)
  have hI (d : ℕ) : I (logRadius b⁻¹ d) = matrix fun j i => G d j i - block γ δ j i := by
    dsimp only [I,G]
    rw [hG,hstep,flux_matrix]
  have hb := Smooth.base_one v
  have hsep : (separation (Fin (q+2))).region = separated (q+2) := region_separated
  refine hF.ascent («b» := width m) (r := b⁻¹) (p := project r n) (Q := connection (block γ δ))
    (π := LinearMap.toContinuousLinearMap ((Jet.project n).toLinearMap.restrictScalars ℝ))
    (δ := jetDot n) (w := pad r n u) (χ := radialCut) (G := mixed a M L (lower a M ψ) (q+2))
    (K := incoming a M L (lower a M ψ) (q+2)) (generator_project w ψ t)
    (commutes w ψ hp.base hE hM (hG 1) (hstep 1)) (fun _ _ hp hd => jet_separate hp hd)
    (fun x _ c => truncate a M L ψ x c) (fun x hx c => ?_) (hφ q)
    (fun x hx => joint_at a M L (lower a M ψ) h (hsep ▸ hx))
    (restrict_ward _ (projection_both _ _) (more p w hφ q))
    (fun x _ => restrict_slots _ (extra_slots a M L (lower a M ψ) x))
    (restrict_regular _ (regular_extra a M L (lower a M ψ) h))
    (projected_tail (rate_nilpotent w (lower a M ψ)) (pad r n) (left r n)
      (fun x => (both_pad _ T x).symm) (more p w hφ q)
      (fun _ hy => extra_joint L (lower a M ψ) h hy)) hχ
    ⟨inv_pos.mpr (zero_lt_one.trans hb),inv_lt_one_of_one_lt₀ hb⟩
    (by rw [both_pad,velocity_rate hu,map_zero]) (by exact_mod_cast v.wide.le)
    (fun c => grid p L (fun _ => rfl) hI hu h hχ
      (fun i _ hy t₀ l => resonance p hu hp hν hS hf hQ hχ hγ hδ i hy t₀ l) c)
    (fun K hK hd c i => leg_contact p hu hp hΔ hν hS hf hQ hχ
      UniqueCFT.Rigidity.Ward.radialCut_test hs hγ hE hJ hM hK (hsep ▸ hd) c i)
  exact ((smooth a M L ψ h c).differentiableOn (by simp)).differentiableAt
    (Smooth.open_separated.mem_nhds (hsep ▸ hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
