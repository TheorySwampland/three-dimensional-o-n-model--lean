module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Action
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low

/-! A signed symmetry of the lowest two columns acts with the same
sign on their normalized inputs at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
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
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Recovery.Letter.Restart.Symmetry (Group3)
open Band (EnergyIndex energyReadings cut)
open Smooth (turn turnMatrix turn_entry)

variable (V : Spectrum s 3) (p : Seed v) {α e : ℝ}

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "I" => EnergyIndex v 3 e
local notation "D" => EnergyIndex v 3 Δ
local notation "K" => normalizedKernel Q

open Band.Path (amount)
open UniqueCFT.Rigidity.Arc (Jet)
open Smooth (turn_posterior input_growth turn_amount entry_pull_power entry_distinct pure_zero)

theorem turn_input (h : Available s) (hd : Δ ≤ 3)
    (g : Group3) (k l : Fin 2) (t : B)
    (ht : (rotate a M V Δ g).mulVec (vector a M V p k) = t • vector a M V p l) (n : ℕ) :
    Scaled a M t (turn v r g ((label V p k).input n)) ((label V p l).input n) := by
  let P := label V p
  let c := (Product.exists_section a M).choose t
  have hc : a.eval M c = t := (Product.exists_section a M).choose_spec t
  let x (n : ℕ) := turn v r g ((P k).input n) - c • (P l).input n
  have hx (n : ℕ) : Selection.Return.Local.posterior s (x (n+1)) = x n := by
    have h₁ (j : Fin 2) : Selection.Return.Local.posterior s ((P j).input (n+1)) =
        (P j).input n := (P j).frame.normalized_step n _
    simp only [x,map_sub,map_smul,← turn_posterior,h₁]
  have hg (j q : ℕ) (hq : 2 ≤ q) : ∃ C ≥ (0:ℝ), ∀ n, amount v M j q (x n) ≤ C*(b^(P k).growth)^n := by
    obtain ⟨C,hC,h₁⟩ := input_growth M (P k) j hq
    obtain ⟨F,hF,h₂⟩ := input_growth M (P l) j hq
    let u := (Jet.box (Fin r) M).card * ∑ d ∈ Jet.box (Fin r) M, |coeff d c|
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    refine ⟨C+u*F,by positivity,fun n => (Product.amount_sub v M j hq _ _).trans ?_⟩
    rw [turn_amount,add_mul,mul_assoc u]
    exact add_le_add (h₁ n) ((Smooth.amount_scalar M hq c _).trans
      (mul_le_mul_of_nonneg_left (h₂ n) hu))
  have hs {T : ℝ} (W : Spectrum s T) (e : ℝ) (i : EnergyIndex v T e) (n : ℕ) :
      W.entry a M i (x n) =
        (∑ j, turnMatrix a M g W e i j * W.entry a M j ((P k).input n)) -
          t * W.entry a M i ((P l).input n) := by
    rw [← turn_entry a M g W (Band.level_range (Band.level_mem i)).2]
    simp only [x,Band.Spectrum.entry,map_sub,map_smul,smul_eq_mul,map_mul,hc]
  have hz₀ (i : D) : V.entry a M i (x 0) = 0 := by
    rw [hs,sub_eq_zero]
    change (rotate a M V Δ g).mulVec (column a M V Δ (label V p k)) i =
      t * column a M V Δ (label V p l) i
    rw [column_label,column_label,ht]
    rfl
  have hz {T : ℝ} (W : Spectrum s T) (e : ℝ) (i : EnergyIndex v T e) (n : ℕ) :
      W.entry a M i (x n) = 0 := by
    by_cases he : e = Δ
    · subst e
      refine entry_pull_power a M W n (fun i => ?_) i
      have h₁ (l : ℕ) : ((Selection.Return.Local.posterior s)^l) (x l) = x 0 := by
        induction l with
        | zero => rfl
        | succ l ih => rw [pow_succ,mul_apply_eq_comp,hx,ih]
      rw [h₁]
      refine ((V.dual Δ).compatible (a.eval M) (a.eval_tail M) le_rfl hd V.outside V.inside
        (W.dual Δ) i (x 0)).trans (sum_eq_zero fun j _ => ?_)
      exact mul_eq_zero_of_right _ (hz₀ j)
    have h₂ (j : EnergyIndex v T e) (u : Fin 2) :
        W.entry a M j ((P u).input n) = 0 := entry_distinct a M W (P u) he j n
    rw [hs]
    simp only [h₂,mul_zero,sum_const_zero,sub_zero]
  intro L
  have hf := (pure_zero a M h hx hg hz n).scalar L
  rw [map_zero,map_zero] at hf
  simp only [x,map_sub,map_smul,smul_eq_mul,map_mul,hc,sub_eq_zero] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
