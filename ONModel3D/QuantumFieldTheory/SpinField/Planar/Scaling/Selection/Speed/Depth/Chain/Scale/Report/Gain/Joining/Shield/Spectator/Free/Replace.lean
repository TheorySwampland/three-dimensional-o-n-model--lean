module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Change the readings inside finitely many disjoint prediction boxes. Each difference is charged at its own small wall before taking the prediction on the enclosing wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian Filter Network
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg prediction_smul
  prediction_add_le)
open Stress.Fixed.Construction (boxWord dist_position_le)
open Stress.Fixed.Gap.Compact (ApartAt)
open Equator.Rigid (axialUnit)
open scoped Topology Classical

variable {a : ℕ → Spacing} {d : ℕ → ℕ} {R : ℝ}
    {n : ℕ} {x : Config 2 n} {y : ℕ → Fin n → Site}
    {r : Fin n → ℝ} {q : ℕ → Fin n → ℕ}

open Stress.Fixed (coordinate_bounded)
open MeasureTheory Finset

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {θ : ℝ} {u : ℕ → ℕ} {X Y : ℕ → Fin n → Observable}

private theorem updated (y : Fin n → Site) (A : Fin n → Observable) (i : Fin n) (f : Observable) :
    boxWord y (Function.update A i f) = fun σ => f (StatisticalMechanics.shift (y i) σ) *
      ∏ j ∈ univ.erase i, A j (StatisticalMechanics.shift (y j) σ) := by
  funext σ
  rw [boxWord,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  refine congrArg (f (StatisticalMechanics.shift (y i) σ) * ·) (prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (mem_erase.mp hj).1]
  rfl

private theorem changed (x : Fin n → Site) (A : Fin n → Observable)
    (i : Fin n) (f : Observable) :
    boxWord x (Function.update A i f) - boxWord x A =
      boxWord x (Function.update A i (f - A i)) := by
  have h := updated x A i (A i)
  rw [Function.update_eq_self] at h
  rw [updated,h,updated]
  exact funext fun _ => (sub_mul ..).symm

theorem replace
    (hb : ∀ k i, IsBoundedObservable (X k i)) (hb' : ∀ k i, IsBoundedObservable (Y k i))
    (hv : ∀ᶠ k in atTop, (∀ i, DependsOn (X k i) (box (u k) : Set Site)) ∧
      (∀ i, DependsOn (Y k i) (box (u k) : Set Site)) ∧
      ApartAt (y k) (fun _ => u k) ∧ 0 < u k ∧ 0 < d k ∧
      ∀ i, StatisticalMechanics.move (y k i) (box (4*u k)) ⊆ box (d k - 1))
    {K : ℝ} (hcost : ∀ᶠ k in atTop, ∀ i, prediction (Y k i) (u k) ≤ K)
    (he : ∀ i, Tendsto (fun k => prediction (X k i - Y k i) (u k)) atTop (𝓝 0)) :
    Tendsto (fun k => prediction (boxWord (y k) (X k) - boxWord (y k) (Y k)) (d k))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := Stress.Fixed.Construction.WallGate.heatedPinning Current.bounded_twist
  let Z (s : Finset (Fin n)) (k : ℕ) (i : Fin n) := if i ∈ s then X k i else Y k i
  have hZ (s : Finset (Fin n)) (k : ℕ) (i : Fin n) : IsBoundedObservable (Z s k i) := by
    unfold Z
    split
    exacts [hb k i,hb' k i]
  have hz (s : Finset (Fin n)) (k : ℕ) : IsBoundedObservable (boxWord (y k) (Z s k)) :=
    IsBoundedObservable.prod _ fun i => (hZ s k i).translate _
  have h (s : Finset (Fin n)) :
      Tendsto (fun k => prediction (boxWord (y k) (Z s k) - boxWord (y k) (Y k)) (d k))
        atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 (r : ℕ) : prediction (0 : Observable) r = 0 := by
        simpa using prediction_smul 0 (0 : Observable) r
      simpa only [Z,notMem_empty,ite_false,sub_self,h0] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
    | @insert i s hi ih =>
      let U k := Function.update (Z s k) i (X k i - Y k i)
      have hm (k) : boxWord (y k) (Z (insert i s) k) - boxWord (y k) (Z s k) =
          boxWord (y k) (U k) := by
        have hu : Z (insert i s) k = Function.update (Z s k) i (X k i) := by
          funext j
          by_cases hj : j = i
          · subst j; simp [Z]
          simp [Z,hj]
        rw [hu,changed,show Z s k i = Y k i from ite_eq_right hi]
      have hw : Tendsto (fun k => C^n *
          ((∏ _j ∈ univ.erase i, (K+1)) * prediction (X k i - Y k i) (u k))) atTop (𝓝 0) := by
        simpa only [mul_zero] using ((he i).const_mul (∏ _j ∈ univ.erase i, (K+1))).const_mul (C^n)
      have hx := hw.add ih
      rw [add_zero] at hx
      refine squeeze_zero' (.of_forall fun _ => prediction_nonneg ..) ?_ hx
      filter_upwards [hv,hcost,eventually_all.mpr fun j => (he j).eventually_le_const one_pos]
        with k h hk hd
      obtain ⟨h₁,h₂,hs,hu,hr,hfit⟩ := h
      have hbU (j) : IsBoundedObservable (U k j) := by
        by_cases hji : j = i
        · subst j; simp only [U,Function.update_self]; exact (hb k i).sub (hb' k i)
        simp only [U,Function.update_of_ne hji]; exact hZ s k j
      have hsU (j) : DependsOn (U k j) (box (u k) : Set Site) := by
        by_cases hji : j = i
        · subst j; simp only [U,Function.update_self]
          intro σ τ he'
          rw [Pi.sub_apply,Pi.sub_apply,h₁ i he',h₂ i he']
        simp only [U,Function.update_of_ne hji,Z]
        split
        exacts [h₁ _,h₂ _]
      have hcostU := Stress.Fixed.Gap.Infinity.product_price
        hs (fun _ => hu) hr hfit hC (fun _ => (hc betaChi Threshold.betaChi_pos.le le_rfl _ hu).1)
        hbU hsU
      have hh : IsBoundedObservable (boxWord (y k) (Y k)) :=
        IsBoundedObservable.prod _ fun j => (hb' k j).translate _
      rw [← sub_add_sub_cancel _ (boxWord (y k) (Z s k)) _]
      refine (prediction_add_le ((hz _ k).sub (hz s k)) ((hz s k).sub hh) _).trans
        (add_le_add ?_ le_rfl)
      rw [hm]
      refine hcostU.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC.le _))
      rw [← prod_erase_mul _ _ (mem_univ i),show U k i = X k i - Y k i from Function.update_self ..]
      refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (g := fun _ => K+1)
        (fun j _ => prediction_nonneg (U k j) (u k))
        fun j hj => ?_) (prediction_nonneg ..)
      simp only [U,Function.update_of_ne (mem_erase.mp hj).1,Z]
      split
      · rw [← sub_add_cancel (X k j) (Y k j),add_comm]
        exact (prediction_add_le (hb' k j) ((hb k j).sub (hb' k j)) _).trans
          (add_le_add (hk j) (hd j))
      exact (hk j).trans (le_add_of_nonneg_right zero_le_one)
  simpa only [Z,mem_univ,ite_true] using h univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
