module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Growth
public import UniqueCFT.Analysis.Rigidity.Ward.Channel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Transfer

/-! The output rows of the insertion near a label form channels of the dilation by one
block, with one critical level. -/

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

open scoped Matrix
open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (pairAt Channels)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label neutral insertionScale insertionCorrection outputKernel)

local notation "β" => ((width m:ℝ)^(3:ℝ))

variable {a M} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

/-- Output levels up to T together with the critical level three. -/
abbrev Levels (v : Model Q Δ m A) (T : ℝ) := {e : ℝ // e ∈ insert 3 (Band.levels v T)}

/-- The critical level. -/
def three (v : Model Q Δ m A) (T : ℝ) : Levels v T := ⟨3,mem_insert_self _ _⟩

/-- Tables of rows at one level, one row for every neutral label. -/
abbrev LevelTable (v : Model Q Δ m A) (r n : ℕ) (T e : ℝ) := Fin r → Band.EnergyIndex v T e → Jet ℂ n

/-- All rows of the insertion at one level. -/
def levelTable (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (V : Spectrum s T) (e : ℝ) (x : Vector) : LevelTable v r n T e :=
  fun l j => legJet p w ψ u V j (neutral p w l) x

def levelStep (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (V : Spectrum s T) (e : ℝ) : Module.End ℝ (Matrix (Fin r) (Band.EnergyIndex v T e) (Jet ℂ n)) where
  toFun X := ((β*β)*b^(-e)) • ((Matrix.of fun i j => Pair.jetRead a M (lower a M ψ) (a.eval M (insertionCorrection w i j)))ᵀ*X*
    ((Matrix.of fun i j => Pair.jetRead a M (lower a M ψ) (a.eval M ((V.layer e).unipotent i j)))ᵀ))
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul,smul_add]
  map_smul' t X := by rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm]; rfl

theorem step_order (V : Spectrum s T) (e : ℝ) : ∃ k,
    (levelStep w ψ V e-((β*β)*b^(-e)) • 1)^k = 0 := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  have hr (f : R) : Jet.constant ℂ n (Φ (a.eval M f)) = ((constantCoeff f:ℝ):ℂ) := by
    change Jet.constant ℂ n (lower a M ψ (a.eval M f)).val = _
    rw [Letter.Period.constant_project a.experiment.zero,Pair.residue_eval]
  let K : Matrix (Fin r) (Fin r) (Jet ℂ n) := Matrix.of fun i j => Pair.jetRead a M (lower a M ψ) (a.eval M (insertionCorrection w i j))
  let U : Matrix (Band.EnergyIndex v T e) (Band.EnergyIndex v T e) (Jet ℂ n) :=
    Matrix.of fun i j => Φ (a.eval M ((V.layer e).unipotent i j))
  refine two_sided (A := Kᵀ-1) (D := Uᵀ-1) (fun i j => ?_) (fun i j => ?_) fun X => ?_
  · have h : constantCoeff (insertionCorrection w j i) = (1 : Matrix (Fin r) (Fin r) ℝ) j i :=
      congrFun (congrFun (Smooth.insertion_correction_zero w) j) i
    change Jet.constant ℂ n (Φ (a.eval M (insertionCorrection w j i))-(1 : Matrix (Fin r) (Fin r) (Jet ℂ n)) i j) = 0
    rw [map_sub,hr,h,Matrix.one_apply,Matrix.one_apply]
    by_cases hij : i = j
    · simp only [hij,ite_true,Complex.ofReal_one,map_one,sub_self]
    · simp only [hij,Ne.symm hij,ite_false,Complex.ofReal_zero,map_zero,sub_self]
  · have h : constantCoeff ((V.layer e).unipotent j i) =
        (1 : Matrix (Band.EnergyIndex v T e) (Band.EnergyIndex v T e) ℝ) j i := by
      rw [Band.Frame.unipotent,Matrix.add_apply,map_add,(V.layer e).zero,add_zero,Matrix.one_apply,
        Matrix.one_apply]
      split
      · exact map_one _
      · exact map_zero _
    change Jet.constant ℂ n (Φ (a.eval M ((V.layer e).unipotent j i))-
      (1 : Matrix (Band.EnergyIndex v T e) (Band.EnergyIndex v T e) (Jet ℂ n)) i j) = 0
    rw [map_sub,hr,h,Matrix.one_apply,Matrix.one_apply]
    by_cases hij : i = j
    · simp only [hij,ite_true,Complex.ofReal_one,map_one,sub_self]
    · simp only [hij,Ne.symm hij,ite_false,Complex.ofReal_zero,map_zero,sub_self]
  · rw [add_sub_cancel,add_sub_cancel]
    rfl

/-- The output rows of the insertion as channels of the dilation by one block. -/
def levelChannels (hu : Moves a M w ψ u) (h : Available s) (V : Spectrum s T) :
    Channels (three v T) fun (e : Levels v T) => levelTable p w ψ u V e.1 where
  r := b⁻¹
  ratio := ⟨inv_pos.mpr (zero_lt_one.trans (Smooth.base_one v)),inv_lt_one_of_one_lt₀ (Smooth.base_one v)⟩
  T e := LinearMap.toContinuousLinearMap (levelStep w ψ V e.1)
  q e := (β*β)*b^(-e.1)
  m e := (step_order (w := w) (ψ := ψ) V e.1).choose
  scale e x hx := by
    funext l i
    refine (legJet_scale p hu h V i l hx).trans ?_
    rw [← mul_assoc β β]
    refine congrArg (((β*β)*b^(-e.1)) • ·) ?_
    refine sum_congr rfl fun j _ => ?_
    exact (sum_mul _ _ _).symm
  order e := by
    let F := levelStep w ψ V e.1
    let c := (β*β)*b^(-e.1)
    have h₁ (k : ℕ) (X : LevelTable v r n T e.1) :
        ((LinearMap.toContinuousLinearMap F-c • 1)^k) X = ((F-c • 1)^k) X := by
      induction k generalizing X with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ (LinearMap.toContinuousLinearMap F-c • 1) k,pow_succ (F-c • 1) k]
        exact ih _
    refine ContinuousLinearMap.ext fun X => ?_
    exact (h₁ _ X).trans (LinearMap.congr_fun (step_order (w := w) (ψ := ψ) V e.1).choose_spec X)
  critical e := by
    have hb := Smooth.base_one v
    have hb₀ := zero_lt_one.trans hb
    have h₁ : (b⁻¹)^3*((β*β)*b^(-e.1)) = b^(3-e.1) := by
      rw [show (b⁻¹)^3 = b^(-(3:ℝ)) by rw [Real.rpow_neg hb₀.le,inv_pow]; norm_cast,
        ← Real.rpow_add hb₀,← Real.rpow_add hb₀,← Real.rpow_add hb₀]
      congr 1
      ring
    rw [h₁]
    constructor
    · intro h₂
      have h₃ : (3:ℝ)-e.1 = 0 := (Real.rpow_right_inj hb₀ hb.ne').mp (h₂.trans (Real.rpow_zero _).symm)
      exact Subtype.ext (by change e.1 = 3; linarith)
    · rintro rfl
      change b^((3:ℝ)-3) = 1
      rw [sub_self,Real.rpow_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
