module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Turn

/-! The rows of an insertion at energy two do not change under the inversion of space. -/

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

attribute [local instance] jetGroup jetSpace

open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (pairAt)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label neutral output outputKernel turn turnMatrix Grid.point Grid.snap pairSite)
open Pair (multiplySeries)

local notation "Turns" => Recovery.Letter.Restart.Symmetry.Spin

variable {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s)

private theorem turn_iterate (g : Group3) (k : ℕ) (x : Test) :
    turn v r g (((posterior s)^k) x) = ((posterior s)^k) (turn v r g x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ,mul_apply_eq_comp,ih,Smooth.turn_posterior,← mul_apply_eq_comp,← pow_succ]

theorem output_turn (h : Available s) (V : Spectrum s T) (he' : e ≤ T) (g : Group3)
    (i : Band.EnergyIndex v T e) (l k : Fin r) (N : ℕ) (y : Site) :
    ∑ j, turnMatrix a M g V e i j*output a M V j ![neutral p w l,neutral p w k] N (pairSite y) =
      output a M V i ![neutral p w l,neutral p w k] N (pairSite (v.U.site g y)) := by
  let x := (neutral p w l).input N
  let x' := (neutral p w k).input N
  have hout (j : Band.EnergyIndex v T e) (y : Site) : output a M V j ![neutral p w l,neutral p w k] N (pairSite y) =
      V.entry a M j (((posterior s)^N) (blend x (linear (S y) x'))) :=
    (leg_group a M V j N (Smooth.batch ![neutral p w l,neutral p w k] N) y).symm
  simp only [hout]
  rw [← Smooth.turn_entry a M g V he',turn_iterate,Smooth.turn_blend,Smooth.turn_shift]
  let F := rowAt V i N
  have h₁ := (Smooth.turn_neutral a M g p w h N l).scalar
    (F.comp (multiplySeries (linear (S (v.U.site g y)) (turn v r g x'))))
  have h₂ := (Smooth.turn_neutral a M g p w h N k).scalar
    (F.comp ((multiplySeries x).comp (linear (S (v.U.site g y)))))
  have h₃ (x y : Test) : F (blend x y) = F (multiplySeries y x) := congrArg F (LocalTest.blend_comm _ _)
  change a.eval M (F (blend (turn v r g x) _)) = a.eval M (F (blend x _))
  rw [h₃]
  refine h₁.trans ?_
  change a.eval M (F (multiplySeries _ x)) = _
  rw [← h₃]
  exact h₂

/-- The action of a symmetry on the smooth output rows of two neutral labels. -/
theorem kernel_turn (h : Available s) (V : Spectrum s T) (he' : e ≤ T) (g : Group3)
    (i : Band.EnergyIndex v T e) (l k : Fin r) {x y : Vector} (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : Tendsto (fun n => Grid.point (width m) n (v.U.site g (Grid.snap (width m) n x))) atTop (𝓝 y)) :
    ∑ j, turnMatrix a M g V e i j*outputKernel a M V j ![neutral p w l,neutral p w k] (pairAt x) =
      outputKernel a M V i ![neutral p w l,neutral p w k] (pairAt y) := by
  have hb : 1 < width m := by exact_mod_cast Smooth.base_one v
  have h₁ := output_moving a M h V i ![neutral p w l,neutral p w k] hy ht
  have h₂ := Settles.sum (J := univ) fun j (_ : j ∈ univ) =>
    (output_moving a M h V j ![neutral p w l,neutral p w k] hx
      (Smooth.Grid.point_snap_tendsto hb x)).linear (LinearMap.mulLeft ℝ (turnMatrix a M g V e i j))
  refine h₂.unique fun ℓ => (h₁ ℓ).congr fun n => congrArg ℓ ?_
  exact (output_turn a M p w h V he' g i l k n _).symm

variable {a M p w} {u : Fin r → Jet ℂ n} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

private theorem legJet_turn (h : Available s) (V : Spectrum s T) (he' : e ≤ T) (g : Group3)
    (i : Band.EnergyIndex v T e) (l : Fin r) {x y : Vector} (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : Tendsto (fun n => Grid.point (width m) n (v.U.site g (Grid.snap (width m) n x))) atTop (𝓝 y)) :
    ∑ j, Pair.jetRead a M (lower a M ψ) (turnMatrix a M g V e i j)*legJet p w ψ u V j (neutral p w l) x =
      legJet p w ψ u V i (neutral p w l) y := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  change ∑ j, Φ _*∑ k, u k*Φ (outputKernel a M V j ![neutral p w l,neutral p w k] (pairAt x)) =
    ∑ k, u k*Φ (outputKernel a M V i ![neutral p w l,neutral p w k] (pairAt y))
  simp only [← kernel_turn a M p w h V he' g i l _ hx hy ht,map_sum,map_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem odd_constant {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f)
    (V : Spectrum s T) (i j : Band.EnergyIndex v T 2) :
    Jet.constant ℂ n (∑ τ : Turns, (Pair.jetRead a M (lower a M ψ) (turnMatrix a M (1,τ) V 2 i j)-
      Pair.jetRead a M (lower a M ψ) (turnMatrix a M (inversion,τ) V 2 i j))) = 0 := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  have hr (f : R) : Jet.constant ℂ n (Φ (a.eval M f)) = ((constantCoeff f:ℝ):ℂ) := by
    change Jet.constant ℂ n (lower a M ψ (a.eval M f)).val = _
    rw [Letter.Period.constant_project a.experiment.zero,Pair.residue_eval]
  have hread {d : ℝ} (hd : d = 2) {y : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
      (hy : Stress.Insertion.Radial.Eigen (Stress.magneticExtension (Equator.Rigid.normalizedKernel Q)) Δ d y)
      (x : regular v.fixed) : ∑ τ : Turns, (Band.read v hy (v.U.onTest v.fixed (1,τ) x)-
        Band.read v hy (v.U.onTest v.fixed (inversion,τ) x)) = 0 := by
    subst hd
    exact odd_reading hν hS hf hQ hy x
  have hc (g : Group3) : Jet.constant ℂ n (Φ (turnMatrix a M g V 2 i j)) =
      ((Band.energyReadings v T (v.U.onTest v.fixed g (term 0 ((V.layer 2).column j))) i:ℝ):ℂ) := by
    change Jet.constant ℂ n (Φ (a.eval M ((V.dual 2).row i (turn v r g ((V.layer 2).column j))))) = _
    rw [hr,(V.dual 2).base,turn,term_linear]
  rw [map_sum]
  simp only [map_sub]
  change ∑ τ : Turns, (Jet.constant ℂ n (Φ _)-Jet.constant ℂ n (Φ _)) = 0
  simp only [hc]
  rw [← Complex.ofReal_zero,← hread i.property ((Band.modeFrame v T).law i.val)
    (term 0 ((V.layer 2).column j)),Complex.ofReal_sum]
  exact sum_congr rfl fun τ _ => (Complex.ofReal_sub _ _).symm

/-- The rows at energy two are even in the position of the insertion. -/
theorem even_row (h : Available s) {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f)
    (V : Spectrum s T) (hT : 2 ≤ T) (i : Band.EnergyIndex v T 2) (l : Fin r) {x : Vector} (hx : x ≠ 0) :
    legJet p w ψ u V i (neutral p w l) (-x) = legJet p w ψ u V i (neutral p w l) x := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  have hb : 1 < width m := by exact_mod_cast Smooth.base_one v
  have hsnap := Smooth.Grid.point_snap_tendsto hb x
  have hs₁ (τ : Turns) (y : Site) : v.U.site (1,τ) y = y := by
    rw [v.sites]
    change Recovery.Letter.Restart.Symmetry.site 1 y = y
    rw [map_one]
    rfl
  have hs₂ (τ : Turns) (n : ℕ) (y : Site) : Grid.point (width m) n (v.U.site (inversion,τ) y) =
      -Grid.point (width m) n y := by
    rw [v.sites]
    funext k
    change ((-(y k):ℤ):ℝ)/b^n = -((y k:ℝ)/b^n)
    rw [Int.cast_neg,neg_div]
  let ζ (x : Vector) (j : Band.EnergyIndex v T 2) := legJet p w ψ u V j (neutral p w l) x
  let P (i j : Band.EnergyIndex v T 2) := ∑ τ : Turns, (Φ (turnMatrix a M (1,τ) V 2 i j)-
    Φ (turnMatrix a M (inversion,τ) V 2 i j))
  let c : ℝ := Fintype.card Turns
  have hP {y : Vector} (hy : y ≠ 0) : (Matrix.of P).mulVec (ζ y) = c • (ζ y-ζ (-y)) := by
    funext i
    change ∑ j, P i j*ζ y j = c • (ζ y i-ζ (-y) i)
    have hy' := Smooth.Grid.point_snap_tendsto hb y
    have h₁ (τ : Turns) : ∑ j, Φ (turnMatrix a M (1,τ) V 2 i j)*ζ y j = ζ y i :=
      legJet_turn h V hT (1,τ) i l hy hy (by simp only [hs₁]; exact hy')
    have h₂ (τ : Turns) : ∑ j, Φ (turnMatrix a M (inversion,τ) V 2 i j)*ζ y j = ζ (-y) i :=
      legJet_turn h V hT (inversion,τ) i l hy (neg_ne_zero.mpr hy) (by simp only [hs₂]; exact hy'.neg)
    simp only [P,sum_mul]
    rw [sum_comm]
    simp only [sub_mul,sum_sub_distrib,h₁,h₂,sum_const,card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,← smul_sub]
  let η := ζ x-ζ (-x)
  have hη : (Matrix.of P).mulVec η = (2*c) • η := by
    change (Matrix.of P).mulVec (ζ x-ζ (-x)) = _
    rw [Matrix.mulVec_sub,hP hx,hP (neg_ne_zero.mpr hx),neg_neg]
    change c • (ζ x-ζ (-x))-c • (ζ (-x)-ζ x) = (2*c) • (ζ x-ζ (-x))
    rw [← smul_sub,two_mul,add_smul,← smul_add]
    congr 1
    abel
  have hN : (Matrix.of P)^(n+1) = 0 := matrix_nilpotent fun i j => odd_constant hν hS hf hQ V i j
  have hk (k : ℕ) : ((Matrix.of P)^k).mulVec η = ((2*c)^k) • η := by
    induction k with
    | zero => rw [pow_zero,pow_zero,Matrix.one_mulVec,one_smul]
    | succ k ih =>
      rw [pow_succ (Matrix.of P) k,← Matrix.mulVec_mulVec,hη,Matrix.mulVec_smul,ih,smul_smul,pow_succ' (2*c) k]
  have hc : (2*c)^(n+1) ≠ 0 := by
    have : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have h₃ := hk (n+1)
  rw [hN,Matrix.zero_mulVec] at h₃
  have h₄ : η = 0 := (smul_eq_zero.mp h₃.symm).resolve_left hc
  exact (sub_eq_zero.mp (congrFun h₄ i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
