module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Prepared
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Motion

/-! The signed two-dimensional subspace is preserved by extension
of scalars, in particular by specialization to a stationary arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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

variable {q : ℕ} {T : ℝ}


open Stress.Fusion.Odd (Full)
open Equator.Rigid (normalizedKernel)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Short.Spin (Seed label rotate vector coord reflect exchange)
open Smooth (turn)
open Band (EnergyIndex)

variable (V : Spectrum s 3) (p : Seed v) {Y : Type} [CommRing Y] [Algebra ℝ Y]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] Y)
    (hf : Full (normalizedKernel Q) Δ) (hd : Δ ≤ 3)

local notation "D" => EnergyIndex v 3 Δ

private theorem square (x : Test) : turn v r halfTurn (turn v r halfTurn x) = x := by
  apply Series.ext
  intro d
  rw [turn,term_linear,term_linear,← v.U.onTest_mul,
    show halfTurn * halfTurn = 1 from rfl,v.U.onTest_one]

include hf hd in
theorem projected (j : D) : ∃ c : Fin 2 → B, ∀ i,
    ((1 - rotate a M V Δ halfTurn) i j) = ∑ k, c k * vector a M V p k i := by
  let y := (V.layer Δ).column j
  let z := y - turn v r halfTurn y
  have h : (rotate a M V Δ halfTurn).mulVec (coord a M V Δ z) = -coord a M V Δ z := by
    have hz : turn v r halfTurn z = -z := by
      dsimp only [z]
      rw [map_sub,square,neg_sub]
    rw [Short.Spin.rotate_coord a M V hd,hz]
    funext i
    simp only [coord,Band.Spectrum.entry,map_neg,Pi.neg_apply]
  obtain ⟨c,hc⟩ := Short.Spin.main_span a M V p hf le_rfl le_rfl hd h
  refine ⟨c,fun i => ?_⟩
  rw [← hc,coord,Band.Spectrum.entry]
  dsimp only [z,y]
  rw [map_sub,map_sub,(V.dual Δ).exact_column,Matrix.sub_apply,Matrix.one_apply]
  split
  · rw [map_one]; rfl
  rw [map_zero]
  rfl

include hf hd in
theorem range {x : D → Y} (hx : ((rotate a M V Δ halfTurn).map φ).mulVec x = -x) :
    ∃ c : Fin 2 → Y, ∀ i, x i = ∑ k, c k * φ (vector a M V p k i) := by
  choose c hc using projected a M V p hf hd
  let L := (1 - rotate a M V Δ halfTurn)
  have hL : L.map φ = 1 - (rotate a M V Δ halfTurn).map φ := by
    ext i j
    simp only [L,Matrix.map_apply,Matrix.sub_apply,map_sub,Matrix.one_apply]
    split <;> simp
  have hs : x = (1/2:ℝ) • (L.map φ).mulVec x := by
    rw [hL,Matrix.sub_mulVec,Matrix.one_mulVec,hx,sub_neg_eq_add,
      ← two_smul ℝ x,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]
  refine ⟨fun k => (1/2:ℝ) • ∑ j, φ (c j k) * x j,fun i => ?_⟩
  refine (congrFun hs i).trans ?_
  simp only [Pi.smul_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,L,hc,map_sum,map_mul,
    sum_mul,smul_mul_assoc,Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => congrArg ((1/2:ℝ) • ·) (mul_right_comm ..)

include hf hd in
theorem scalar {x : Fin 2 → D → Y}
    (ho : ((rotate a M V Δ halfTurn).map φ).mulVec (x 0) = -x 0)
    (hr : ((rotate a M V Δ reflect).map φ).mulVec (x 0) = -x 0)
    (hs : ((rotate a M V Δ exchange).map φ).mulVec (x 0) = x 1) :
    ∃ z : Y, ∀ k i, x k i = z * φ (vector a M V p k i) := by
  let y (k : Fin 2) := φ ∘ vector a M V p k
  have hm (g : Group3) (k : Fin 2) :
      ((rotate a M V Δ g).map φ).mulVec (y k) =
        φ ∘ (rotate a M V Δ g).mulVec (vector a M V p k) :=
    funext fun i => (φ.toRingHom.map_mulVec _ _ i).symm
  obtain ⟨c,hc⟩ := range a M V p φ hf hd ho
  have hx : x 0 = c 0 • y 0 + c 1 • y 1 := by
    funext i
    rw [hc,Fin.sum_univ_two]
    rfl
  have h₁ : ((rotate a M V Δ reflect).map φ).mulVec (y 0) = -y 0 := by
    rw [hm,Short.Spin.rotate_negative a M V p hd]
    funext i
    simp only [y,Function.comp_apply,Pi.neg_apply,map_neg]
  have h₂ : ((rotate a M V Δ reflect).map φ).mulVec (y 1) = y 1 := by
    rw [hm,Short.Spin.rotate_positive a M V p hd]
  have h₀ := Short.Spin.single hr h₁ h₂ hx
  rw [h₀,Matrix.mulVec_smul,hm,Short.Spin.rotate_exchange a M V p hd] at hs
  refine ⟨c 0,fun k i => ?_⟩
  refine Fin.cases (congrFun h₀ i) (fun j => ?_) k
  rw [show j.succ = (1:Fin 2) from congrArg Fin.succ (Subsingleton.elim j 0)]
  exact congrFun hs.symm i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end
