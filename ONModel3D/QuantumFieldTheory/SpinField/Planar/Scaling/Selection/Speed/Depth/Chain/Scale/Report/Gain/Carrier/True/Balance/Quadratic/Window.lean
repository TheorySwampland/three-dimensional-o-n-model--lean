module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Price
import Mathlib.Tactic.Positivity

/-! Transfer input distance to every smaller word in both layers.
The same receiving history supplies both covariance separation estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference NonGaussian
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Tier (Route)
open Meet.Taylor (table loss)
open Meet.Reading (Hilbert positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {U A : Type} [Fintype U] [Fintype A]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {s N k m a I : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {J : Word A m → Law U}
    {b : U → A} {G : Book (Word A m) U} {μ : Schedule} {r : Route A (Word A m)}
    {p q p' q' : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {κ y d D c C L e : ℝ}

structure WindowBound (P : Precision) (κ y : ℝ) (a m N : ℕ) : Prop where
  positive : 0 < y
  size : Within P (combine N m)
  floor : ∀ n ≤ combine N m, loss κ (box n) ≤ P.H
  level : ∀ n ≤ combine N m, (2*logLevel κ a n y)^2 ≤ P.err 2

omit [Nonempty A] in
theorem WindowBound.fine (h : WindowBound P κ y a m N)
    (hκ : 0 < κ) (hl : Lower p κ) (hl' : Lower q κ)
    (hk : 0 < k) (hdis : distance (2*(2*k)) a p q ≤ y) {n : ℕ} (hn : n ≤ combine N m) :
    Parcel P (table p (Meet.Reading.positive hl hκ) (box n)) (table q (Meet.Reading.positive hl' hκ) (box n)) k 16 :=
  ((distance_close hκ hl hl' (by omega) hdis n).lower
    (level_pos _ _ _ h.positive) hk (by omega)).parcel (h.level n hn)

theorem WindowBound.coarse (h : WindowBound P κ y a m N)
    (hκ : 0 < κ) (hl : Lower p κ) (hl' : Lower q κ)
    (hk : 0 < k) (hdis : distance (2*(2*k)) a p q ≤ y)
    (t : Track A r J b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hp' : ∀ S x, 0 < entries p' S x) (hq' : ∀ S x, 0 < entries q' S x)
    (hs : K.push p = p') (ht : K.push q = q') {n : ℕ} (hn : n ≤ N) :
    Parcel P (table p' hp' (box n)) (table q' hq' (box n)) k 16 := by
  have hu := block_close hκ hl hl' (by omega) hdis m n
  have hv := (hu.tape J).output hk (level_pos _ _ _ h.positive)
    (t.image _) (t.image _)
  rw [block_output hr _ hp' hs,block_output hr _ hq' ht] at hv
  refine ⟨2,_,hv.right,Precision.observed_bound hv.nonneg ?_ ?_⟩
  · exact h.floor _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)
  have h₀ := level_pos κ a (combine n m) h.positive
  refine (pow_le_pow_left₀ h₀.le (le_mul_of_one_le_left h₀.le (by norm_num : (1:ℝ) ≤ 2)) 2).trans ?_
  exact h.level _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)

omit [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty A] in
theorem Display.pairing (h : Display (blockTable q hq m) J b hq' c C)
    (hc₀ : 0 < c) (hC : 0 ≤ C) (hB : 1+C ≤ P.H)
    (hk : 2 ≤ k) (hs : 32 ≤ s) (hn : 72*s ≤ N)
    (hw : Within P N) (he : exp (-(c/k*s)) ≤ P.E) :
    Pairing P (fun n => tape (blockTable q hq m n) J) (b ∘ Prod.snd) hq' k s N := by
  have ho {n : ℕ} (hle : s ≤ n) : C*exp (-(c*n)) ≤ (P.err 1)^k := by
    refine le_trans ?_ ((root_decay (by omega : 0 < k) hC c s).trans ?_)
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hc₀.le))) hC
    rw [Precision.err,pow_one]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hB he (Real.exp_pos _).le P.pos.le) k
  exact ⟨hk,by omega,hn,hw,fun {_ _ _} h₀ => (h.consistent h₀).tape_crop J,
    h.send,⟨_,h.shield _ (by omega),ho (by omega)⟩,⟨_,h.shield _ (by omega),ho (by omega)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
