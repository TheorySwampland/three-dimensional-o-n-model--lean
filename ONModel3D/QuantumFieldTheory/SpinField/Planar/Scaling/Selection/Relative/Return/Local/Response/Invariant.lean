module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Range

/-! With a symmetric cutoff the near sum around a neutral mark is again neutral at
energy three. Its limit is one matrix of jets, common to all output bands. -/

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

open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Letter.Period (seriesPartial)
open Smooth (Available neutral turn layerTurn)

/-- The cutoff does not change under the lattice symmetries. -/
def Symmetric (v : Model Q Δ m A) (χ : Vector → ℝ) : Prop :=
  ∀ (g : Group3) (k : ℕ) (y : Site), χ (site (width m) k (v.U.site g y)) = χ (site (width m) k y)

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)} (hu : Moves a M w ψ u)

/-- One reading at energy three after a number of steps. -/
def lowRow (i : EnergyIndex v 3) (k : ℕ) : Test →ₗ[R] R := (p.row i).comp ((posterior s)^k)

private theorem turn_power (g : Group3) (k : ℕ) (x : Test) :
    turn v r g (((posterior s)^k) x) = ((posterior s)^k) (turn v r g x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ,mul_apply_eq_comp,ih,Smooth.turn_posterior,← mul_apply_eq_comp,← pow_succ]

include hu

theorem nearJet_fixed (h : Available s) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (hs : Symmetric v χ) (g : Group3) (k : ℕ) (i : EnergyIndex v 3) (q : Fin r) :
    ∑ j, (lower a M ψ (layerTurn a M p g i j)).val *
        nearJet a M (lower a M ψ) w u χ k (lowRow p j k) ((neutral p w q).input k) =
      nearJet a M (lower a M ψ) w u χ k (lowRow p i k) ((neutral p w q).input k) := by
  obtain ⟨V⟩ := h.2 3 le_rfl
  let N := (neutral p w q).input k
  let H : Test →ₗ[R] R := (lowRow p i k).comp (turn v r g)
  have hH (x : Test) : a.eval M (H x) = ∑ j, layerTurn a M p g i j * a.eval M (lowRow p j k x) := by
    change a.eval M (p.row i (((posterior s)^k) (turn v r g x))) = _
    rw [← turn_power,Smooth.layer_turn a M p V]
    rfl
  rw [← nearJet_reading (lower a M ψ) hχ k (fun j => lowRow p j k) (layerTurn a M p g i) hH,
    ← nearJet_agrees hu χ k (lowRow p i k) (Smooth.turn_neutral a M g p w h k q)]
  have h₁ (y : Site) : insertedJet a M (lower a M ψ) u H N w.centered y =
      insertedJet a M (lower a M ψ) u (lowRow p i k) (turn v r g N) w.centered (v.U.site g y) := by
    refine sum_congr rfl fun l _ => ?_
    change u l * (lower a M ψ (a.eval M (lowRow p i k (turn v r g (blend N _))))).val = _
    rw [Smooth.turn_blend,Smooth.turn_shift,Smooth.turn_centered]
  have h₂ : markJet a M (lower a M ψ) u H N =
      markJet a M (lower a M ψ) u (lowRow p i k) (turn v r g N) := by
    refine sum_congr rfl fun l _ => ?_
    rw [Smooth.turn_partial]
    rfl
  change nearJet a M (lower a M ψ) w u χ k H N = nearJet a M (lower a M ψ) w u χ k _ (turn v r g N)
  rw [nearJet,nearJet,h₂]
  congr 1
  refine (finsum_congr fun y => ?_).trans (finsum_comp_equiv (v.U.site g) (f := fun y =>
    χ (site (width m) k y) • insertedJet a M (lower a M ψ) u (lowRow p i k) (turn v r g N) w.centered y))
  rw [h₁,hs]

private theorem row_limit (h : Available s) {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (hs : Symmetric v χ) : ∃ γ : Fin r → Fin r → Jet ℂ n,
      ∀ (i : EnergyIndex v 3) (q : Fin r),
      Settles (fun k => nearJet a M (lower a M ψ) w u χ k (lowRow p i k) ((neutral p w q).input k))
        (∑ l, (lower a M ψ (a.eval M (p.row i (w.centered l)))).val * γ l q) := by
  obtain ⟨V₃⟩ := h.2 3 le_rfl
  let φ := lower a M ψ
  let c (i : EnergyIndex v 3) (j : Band.EnergyIndex v 3 3) : B :=
    a.eval M (p.row i ((V₃.layer 3).column j))
  have hc (i : EnergyIndex v 3) (k : ℕ) (x : Test) : a.eval M (lowRow p i k x) =
      ∑ j, c i j * a.eval M (rowAt V₃ j k x) :=
    (V₃.dual 3).compatible (a.eval M) (a.eval_tail M) le_rfl le_rfl V₃.outside V₃.inside
      (Band.lowRows p) i (((posterior s)^k) x)
  choose x hx using fun (j : Band.EnergyIndex v 3 3) (q : Fin r) =>
    exists_near h hν hS hf hQ he hu V₃ (neutral p w q) hχ j
  let ξ (q : Fin r) (i : EnergyIndex v 3) := ∑ j, (φ (c i j)).val * x j q
  have hξ (q : Fin r) (i : EnergyIndex v 3) : Settles
      (fun k => nearJet a M φ w u χ k (lowRow p i k) ((neutral p w q).input k)) (ξ q i) := by
    have h₁ := Settles.sum (J := univ) fun j _ => (hx j q).linear (LinearMap.mulLeft ℝ (φ (c i j)).val)
    refine fun ℓ => (h₁ ℓ).congr fun k => congrArg ℓ ?_
    exact (nearJet_reading φ hχ k (fun j => rowAt V₃ j k) (c i) (hc i k) _).symm
  have hfix (q : Fin r) (g : Group3) (i : EnergyIndex v 3) :
      ∑ j, (φ (layerTurn a M p g i j)).val * ξ q j = ξ q i := by
    have h₁ := Settles.sum (J := univ) fun j _ =>
      (hξ q j).linear (LinearMap.mulLeft ℝ (φ (layerTurn a M p g i j)).val)
    refine Settles.unique (f := fun k => nearJet a M φ w u χ k (lowRow p i k)
      ((neutral p w q).input k)) (fun ℓ => (h₁ ℓ).congr fun k => congrArg ℓ ?_) (hξ q i)
    exact nearJet_fixed p hu h hχ hs g k i q
  choose γ hγ using fun q => Smooth.invariant_range a M p w V₃ φ (hfix q)
  refine ⟨fun l q => γ q l,fun i q => ?_⟩
  rw [← hγ q i]
  exact hξ q i

set_option maxHeartbeats 800000 in
/-- The limits of the near sums at energy three are neutral combinations. -/
theorem neutral_limit (h : Available s) {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (hs : Symmetric v χ) : ∃ γ : Fin r → Fin r → Jet ℂ n,
      ∀ {T : ℝ} (V : Spectrum s T) (j : Band.EnergyIndex v T 3) (q : Fin r),
      Settles (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt V j k) ((neutral p w q).input k))
        (∑ l, (lower a M ψ (V.entry a M j (w.centered l))).val * γ l q) := by
  obtain ⟨V₃⟩ := h.2 3 le_rfl
  obtain ⟨γ,hξ⟩ := row_limit p hu h hν hS hf hQ hχ hs
  let φ := lower a M ψ
  let Φ := Pair.jetRead a M φ
  refine ⟨γ,fun V j q => ?_⟩
  let d (i : EnergyIndex v 3) : B := a.eval M ((V.dual 3).row j (z.column i))
  have hd (x : Test) : V.entry a M j x = ∑ i, d i * a.eval M (p.row i x) :=
    (Band.lowRows p).compatible (a.eval M) (a.eval_tail M) le_rfl le_rfl V₃.outside V₃.inside
      (V.dual 3) j x
  have h₁ := Settles.sum (J := univ) fun i _ => (hξ i q).linear (LinearMap.mulLeft ℝ (φ (d i)).val)
  have he' : ∑ i, (φ (d i)).val * ∑ l, (φ (a.eval M (p.row i (w.centered l)))).val * γ l q =
      ∑ l, (φ (V.entry a M j (w.centered l))).val * γ l q := by
    have hΦ (y : B) : (φ y).val = Φ y := rfl
    simp only [hΦ]
    simp only [hd,map_sum,map_mul,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => (mul_assoc ..).symm
  rw [← he']
  refine fun ℓ => (h₁ ℓ).congr fun k => congrArg ℓ ?_
  exact (nearJet_reading φ hχ k (fun i => lowRow p i k) d (fun x => hd (((posterior s)^k) x)) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
