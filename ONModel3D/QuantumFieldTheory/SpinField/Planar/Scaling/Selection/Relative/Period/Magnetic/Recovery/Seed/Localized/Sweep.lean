module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Outer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Variation.Slot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Repeatedly replace exterior labels by local magnetic tests. The error tends to zero after the full cubic normalization even when the observation remains a moving jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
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

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

open Letter.Period.Magnetic.Short (Advances)
open Product (indices)
variable {t : MvPowerSeries (Fin r) ℝ} {α : ℝ}
    {P : Fin q → Label s} {ψ u}

theorem change_slot (f : Fin q → Test) (i : Fin q) (g h z : Test) (d : ℕ) :
    mixed a M t x (Function.update f i (g-h)) z d =
      mixed a M t x (Function.update f i g) z d - mixed a M t x (Function.update f i h) z d := by
  simp only [mixed,Short.snap_origin,Response.joint_raw]
  rw [← mul_sub,← map_sub,← LinearMap.sub_apply,← map_sub,
    Smooth.grouped_update_sub _ Product.indices_nodup _ _ _ (by simp [indices])]

def trial (P : Fin q → Label s) (g : Fin q → Test) (D : Finset (Fin q)) (i : Fin q) :=
  if i ∈ D then g i else batch P 0 i

theorem sweep (ha : Available s) (ht : constantCoeff t = b^(-Δ))
    (hp : ∀ i, Advances a M (a.eval M t) (P i))
    (hu : Moves a M w ψ u) (hl : Δ < α) (hd : α ≤ 3)
    {H : Fin r → Test} (hH : Chosen a M V w N H) (hx : Function.Injective (origin x))
    (hP : ∀ i, V.Above a M Δ (batch P 0 i))
    (g : Fin q → Test) (hg : ∀ i, V.Above a M Δ (g i))
    (he : ∀ i, V.Above a M α (g i-batch P 0 i))
    (L : Dual ℝ (Jet ℂ n)) (D : Finset (Fin q)) :
    Tendsto (fun d => ∑ j, weigh a M (lower a M ψ) L (u j)
      (mixed a M t x (trial P g D) (H j) d)) atTop
      (𝓝 (L (∑ j, u j * jetRead a M (lower a M ψ)
        (kernel a M (Fin.cons (Smooth.neutral p w j) P) (region (origin x)))))) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [show trial P g ∅ = batch P 0 from funext fun i => ite_eq_right (notMem_empty i)]
    exact chosen_limit w p ht hp ha hu (hl.le.trans hd) hH hP hx L
  | @insert i D hi ih =>
    let f := trial P g D
    have h₁ : trial P g (insert i D) = Function.update f i (g i) := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self,trial,ite_eq_left (mem_insert_self _ _)]
      rw [Function.update_of_ne hj]
      simp only [trial,f,mem_insert,hj,false_or]
    have h₂ : Function.update f i (batch P 0 i) = f := by
      have he : f i = batch P 0 i := ite_eq_right hi
      rw [← he,Function.update_eq_self]
    have herr := outer_drop w ha ht hl hd hH hx (Function.update f i (g i-batch P 0 i)) i
      (by rw [Function.update_self]; exact he i)
      (fun j hj => by
        rw [Function.update_of_ne hj]
        unfold f trial
        split
        · exact hg j
        exact hP j)
    have ht' := tendsto_finsetSum univ fun k _ => herr k (weigh a M (lower a M ψ) L (u k))
    simp only [map_zero,sum_const_zero] at ht'
    have hh := ht'.add ih
    rw [zero_add] at hh
    refine hh.congr fun d => ?_
    rw [h₁,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [change_slot,h₂,map_sub]
    exact sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
