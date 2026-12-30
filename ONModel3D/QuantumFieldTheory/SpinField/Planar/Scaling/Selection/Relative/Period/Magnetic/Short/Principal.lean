module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Transfer
import Mathlib.Tactic.Ring

/-! At the lowest odd layer, read directly against two magnetic
labels. The vanishing of all other outputs below the circle is
checked at depth zero and propagated in that layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Critical Reference Reference.Action Reference.Action.Series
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

variable {p q : ℕ} {T : ℝ}
open Letter.Period.Magnetic.Germ (WeakBound)

structure Principal (V : Spectrum s 3) (P : Fin q → Label s) (W : Fin 2 → Label s)
    (x : Cloud q) (t : B) (α : ℝ) (c : Fin 2 → B) : Prop where
  lower : Δ ≤ α
  upper : α ≤ 3
  inputs : ∀ i, Advances a M t (P i)
  degree : ∀ i, (W i).energy = Δ
  labels : ∀ i, Advances a M t (W i)
  main : ∀ i : Band.EnergyIndex v 3 Δ, outputKernel a M V i P (region x) =
    ∑ j, c j * column a M V Δ (W j) i
  other : ∀ e ≤ α, e ≠ Δ → ∀ i : Band.EnergyIndex v 3 e, outputKernel a M V i P (region x) = 0

def primary (W : Fin 2 → Label s) (O : Fin p → Label s) (y : Cloud p) (c : Fin 2 → B) :=
  ∑ j, c j * kernel a M (Fin.cons (W j) O : Fin (p+1) → Label s) (region (origin y))

private theorem head_at (h : Available s) (V : Spectrum s 3) (O : Fin p → Label s)
    {y : Cloud p} (hy : Function.Injective (origin y)) {e : ℝ} (he : e ≤ 3)
    (W : Label s) (hw : W.energy = e) :
    kernel a M (Fin.cons W O : Fin (p+1) → Label s) (region (origin y)) =
      ∑ i : Band.EnergyIndex v 3 e, column a M V e W i *
        kernel a M (outer V O e i) (region (origin y)) := by
  subst e
  exact head_change a M V O h hy W he

variable {a M} {V : Spectrum s 3} {P : Fin q → Label s} {W : Fin 2 → Label s}
    {x : Cloud q} {t : QuotientRing (Fin r) a.drift M} {α : ℝ}
    {c : Fin 2 → QuotientRing (Fin r) a.drift M}
    (hp : Principal a M V P W x t α c) (h : Available s)
    (U : Spectrum s T) (O : Fin p → Label s) {y : Cloud p}
    (hx : Function.Injective x) (hy : Function.Injective (origin y))

include hp h hx hy

theorem Principal.main_block (n : ℕ) :
    block a M U P O t Δ x y n = t^n * primary a M W O y c := by
  have hd := hp.lower.trans hp.upper
  have hk (j : Fin 2) := head_at a M h V O hy hd (W j) (hp.degree j)
  rw [block_change a M U V P O t h hd hx hy]
  simp only [block,primary,hk,common_power V h hp.inputs hx W hp.labels c hp.main,
    Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem Principal.low_zero {e : ℝ} (he : e ≤ α) (hne : e ≠ Δ) (n : ℕ) :
    block a M U P O t e x y n = 0 := by
  rw [block_change a M U V P O t h (he.trans hp.upper) hx hy]
  exact sum_eq_zero fun j _ => by rw [absent V h hp.inputs hx (hp.other e he hne),Pi.zero_apply,
    zero_mul]

theorem Principal.weak_block {e : ℝ} (hne : e ≠ Δ) :
    WeakBound (fun n => (b^α)^n • block a M U P O t e x y n) := by
  rcases le_or_gt e α with he|he
  · intro L
    exact ⟨0,fun n => by dsimp only; rw [hp.low_zero h U O hx hy he hne,smul_zero,map_zero,abs_zero]⟩
  have hb := Smooth.base_one v
  have hn := Real.rpow_lt_rpow_of_exponent_lt hb he
  have hg := (Real.rpow_pos_of_pos (one_pos.trans hb) α).le
  simp only [block,Finset.smul_sum,← smul_mul_assoc]
  refine weak_sum (s := univ) fun i _ => ?_
  intro L
  exact coefficient_bound U h hp.inputs hx hg hn i
    (L.comp (LinearMap.mulRight ℝ (kernel a M (outer U O e i) (region (origin y)))))

theorem Principal.weak_expansion :
    WeakBound (fun n => (b^α)^n • ((t^q)^n * expansion a M U P O (smaller m n x) y -
      t^n * primary a M W O y c)) := by
  let E := insert Δ (Band.levels v T)
  have ht (n) : ∑ e ∈ E, block a M U P O t e x y n =
      (t^q)^n * expansion a M U P O (smaller m n x) y := by
    rw [expansion_sum]
    by_cases he : Δ ∈ Band.levels v T
    · rw [show E = Band.levels v T from insert_eq_of_mem he]
    rw [show E = insert Δ (Band.levels v T) from rfl,sum_insert he,
      show block a M U P O t Δ x y n = 0 from
        sum_eq_zero fun j _ => (he (Band.level_mem j)).elim,zero_add]
  have hs (n) : (t^q)^n * expansion a M U P O (smaller m n x) y - t^n * primary a M W O y c =
      ∑ e ∈ E.erase Δ, block a M U P O t e x y n := by
    rw [← ht,← hp.main_block h U O hx hy,sum_erase_eq_sub (mem_insert_self _ _)]
  simp only [hs,Finset.smul_sum]
  exact weak_sum (s := E.erase Δ) fun e he => hp.weak_block h U O hx hy (mem_erase.mp he).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
