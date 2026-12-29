module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leibniz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Family

/-! Change the depth of the mark and of the reading together at a fixed cutoff.
The near sum then transforms by the transfer of the output band, the inverse
transfer of the mark and the logarithmic derivative of the latter. -/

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
open UniqueCFT.Rigidity.Profile (Vector Cutoff)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available insertionScale neutral)

variable {a M} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}

private theorem scale_add (w : Letter.Period.Neutral s) (k l : ℕ) (i j : Fin r) :
    insertionScale w (k+l) i j = ∑ q, insertionScale w l q j * insertionScale w k i q := by
  have h : (Smooth.insertionCorrection w^(k+l)) i j =
      ∑ q, (Smooth.insertionCorrection w^k) i q * (Smooth.insertionCorrection w^l) q j := by
    rw [pow_add,Matrix.mul_apply]
  unfold insertionScale
  rw [h,pow_add,map_mul,mul_sum]
  exact sum_congr rfl fun q _ => by ring

private theorem insertion_add (w : Letter.Period.Neutral s) (x : Fin r → Test) (k l : ℕ) (j : Fin r) :
    Smooth.normalizedInsertion w x (k+l) j =
      ∑ q, insertionScale w l q j • Smooth.normalizedInsertion w x k q := by
  have h (i : Fin r) : insertionScale w (k+l) i j • x i =
      ∑ q, insertionScale w l q j • (insertionScale w k i q • x i) := by
    rw [scale_add]
    have h₁ : (∑ q, insertionScale w l q j*insertionScale w k i q) • x i =
        ∑ q, (insertionScale w l q j*insertionScale w k i q) • x i :=
      Finset.sum_smul («R» := MvPowerSeries (Fin r) ℝ) (M := Test)
    exact h₁.trans (sum_congr rfl fun q _ => mul_smul _ _ _)
  simp only [Smooth.normalizedInsertion,h,smul_sum]
  exact sum_comm

theorem neutral_shift (hi : Inner v) (k l : ℕ) (j : Fin r) :
    Product.Agrees a M ((neutral p w j).input (k+l))
      (∑ q, insertionScale w l q j • (neutral p w q).input k) := by
  have h (n : ℕ) (j : Fin r) (J : Dual ℝ (regular v.fixed)) :
      a.eval M (evaluate J ((neutral p w j).input n)) =
        a.eval M (evaluate J (Smooth.insertionInput w n j)) -
          a.eval M (evaluate J (Smooth.remainderInput p w n j)) := by
    rw [Smooth.insertion_split a M p w hi n j J,map_add,map_add,add_sub_cancel_right]
  intro J
  rw [h,Smooth.insertionInput,Smooth.remainderInput,insertion_add,insertion_add]
  simp only [map_sum,evaluate_smul,map_mul,h,mul_sub,sum_sub_distrib]
  rfl

/-- The transfer of the readings of one band through a number of steps. -/
def rowTransfer (V : Spectrum s T) (e : ℝ) (l : ℕ) (i j : Band.EnergyIndex v T e) : B :=
  ((b^(-e))^l) • (((a.eval M).toRingHom.mapMatrix (V.layer e).unipotent)^l) i j

theorem rowAt_shift (V : Spectrum s T) (i : Band.EnergyIndex v T e) (k l : ℕ) (x : Test) :
    a.eval M (rowAt V i (k+l) x) = ∑ j, rowTransfer (a := a) (M := M) V e l i j *
      a.eval M (rowAt V j k x) := by
  let U := (a.eval M).toRingHom.mapMatrix (V.layer e).unipotent
  have h₁ (i : Band.EnergyIndex v T e) (y : Test) : V.entry a M i (posterior s y) =
      b^(-e) • ∑ j, U i j * V.entry a M j y := by
    rw [V.motion]
    congr 1
    have hU (j) : U i j = (if i = j then 1 else 0) + a.eval M ((V.layer e).increment i j) := by
      change a.eval M ((1+(V.layer e).increment) i j) = _
      rw [Matrix.add_apply,map_add,Matrix.one_apply]
      split
      · rw [map_one]
      · rw [map_zero]
    simp only [hU,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  have h₂ (l : ℕ) (i : Band.EnergyIndex v T e) (y : Test) : V.entry a M i (((posterior s)^l) y) =
      ((b^(-e))^l) • ∑ j, (U^l) i j * V.entry a M j y := by
    induction l generalizing i with
    | zero =>
      simp only [pow_zero,one_apply_eq_self,one_smul]
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · rw [Matrix.one_apply_eq,one_mul]
      · intro j _ hj
        rw [Matrix.one_apply_ne hj.symm,zero_mul]
    | succ l ih =>
      rw [pow_succ',mul_apply_eq_comp,h₁]
      simp only [ih,mul_smul_comm,← smul_sum]
      rw [smul_smul,← pow_succ']
      congr 1
      simp only [pow_succ' U,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
      exact sum_comm
  have hk : rowAt V i (k+l) x = (V.dual e).row i (((posterior s)^l) (((posterior s)^k) x)) := by
    rw [rowAt,Nat.add_comm k l,pow_add]
    rfl
  rw [hk]
  refine (h₂ l i (((posterior s)^k) x)).trans ?_
  rw [smul_sum]
  exact sum_congr rfl fun j _ => (smul_mul_assoc ..).symm

theorem rowAt_input (V : Spectrum s T) (i : Band.EnergyIndex v T e) (P : Smooth.Label s) (k : ℕ) :
    rowAt V i k (P.input k) = (V.dual e).row i (P.input 0) := by
  change (V.dual e).row i (((posterior s)^k) (P.input k)) = _
  rw [Smooth.input_power P le_rfl,Nat.sub_self]

section Law

variable {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)} (hu : Moves a M w ψ u)

include hu

theorem nearJet_shift (hi : Inner v) (V : Spectrum s T) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (k l : ℕ) (j : Band.EnergyIndex v T e) (q : Fin r) :
    nearJet a M (lower a M ψ) w u χ k (rowAt V j (k+l)) ((neutral p w q).input (k+l)) =
      ∑ j', (lower a M ψ (rowTransfer (a := a) (M := M) V e l j j')).val * ∑ i,
        ((lower a M ψ (a.eval M (insertionScale w l i q))).val *
            nearJet a M (lower a M ψ) w u χ k (rowAt V j' k) ((neutral p w i).input k) +
          RealJet.dot n (ψ (a.eval M (insertionScale w l i q))) *
            (lower a M ψ (V.entry a M j' ((neutral p w i).input 0))).val) := by
  rw [nearJet_reading (lower a M ψ) hχ k (fun j' => rowAt V j' k)
    (fun j' => rowTransfer (a := a) (M := M) V e l j j') (fun x => rowAt_shift V j k l x)]
  refine sum_congr rfl fun j' _ => congrArg _ ?_
  rw [nearJet_agrees hu χ k _ (neutral_shift p hi k l q),nearJet_combination hu hχ]
  refine sum_congr rfl fun i _ => ?_
  rw [rowAt_input]
  rfl

end Law

/-- The near sum around a neutral mark settles in the jet space. -/
theorem exists_near (h : Available s) {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ f) (he : Outer v) {ψ : B →ₐ[ℝ] RealJet (n+1)}
    (hu : Moves a M w ψ u) (V : Spectrum s T) (P : Smooth.Label s) {χ : Vector → ℝ} {ρ : ℝ}
    (hχ : Cutoff χ ρ) (j : Band.EnergyIndex v T e) : ∃ x, Settles
      (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt V j k) (P.input k)) x := by
  refine exists_settles fun ℓ => ?_
  obtain ⟨x,hx⟩ := near_tendsto h (hu.balanced ℓ) hν hS hf hQ he P V j hχ
  exact ⟨x,hx.congr fun k => (nearJet_apply hχ k _ _ ℓ).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
