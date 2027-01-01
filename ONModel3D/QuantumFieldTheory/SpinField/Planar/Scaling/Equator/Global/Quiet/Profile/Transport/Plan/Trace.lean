module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plan.Resolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the scalar price directly from the exact trace on the same
lattice wall. This keeps the price uniform even at a moving time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Insertion (expense Pricing)
variable {ν : State} {B : ℝ} {s : Scales} {c : Costs ν} {κ : Primitive.Control}
    {σ : ℝ} {D N : ℕ → ℝ}

open Insertion (Frame)
open Frame (Shell)
open Selection.Observation.Estimate.Discrete (Raw)
variable {Λ : Shell ν B κ} {Y : ℕ → Observable} {V : ℕ → Fin 3 → Observable}
    {U : ℕ → Raw} {J L A H C : ℝ}

open Rigid.Special.Final (Rates)
open Rigid.Special.Source (Room)
variable {δ δ₀ C₀ : ℝ} {a : Record ν B κ} {r₀ : Rates}

open Insertion (Edge Entries)
open Selection.Speed (spacing)
variable {F : Frame} {w j e u v : ℝ} {U₀ : Raw}
    {Y₀ : Observable} {V₀ : Fin 3 → Observable}
    {i : ℕ} {t ξ α : ℝ}

structure Local (F : Frame) (u : ℝ) (U : Raw) (L : ℝ) (c : Costs F.ν) : Prop where
  laws : Laws F u U L c
  price : u^3 * prediction F.A (core F u) ≤ L

theorem local_of_laws {c : Costs F.ν} (h : Laws F u U₀ L c) :
    Local F u U₀ (3*L) c := by
  let Z := Count.corrected (spacing F.t) U₀ F.A
  have hl : L ≤ 3*L := by linarith only [h.positive]
  have ht := h.entries
  refine ⟨{h with positive := h.positive.trans_le hl, entries :=
    ⟨ht.scalar,ht.support,fun i j => (ht.price i j).trans hl⟩},?_⟩
  have hb (i : Fin 3) : IsBoundedObservable (Z i i) := (ht.scalar i i).bounded
  have he : F.A = Z 0 0 + Z 1 1 + Z 2 2 := by
    simpa only [Fin.sum_univ_three] using
      (Count.corrected_trace (spacing F.t) h.trace F.A).symm
  have hh := (prediction_add_le ((hb 0).add (hb 1)) (hb 2) (core F u)).trans
    (add_le_add (prediction_add_le (hb 0) (hb 1) _) le_rfl)
  have hp := h.place.aperture.1
  rw [he]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ u^3)).trans ?_
  rw [mul_add,mul_add,show 3*L = L+L+L by ring]
  exact add_le_add (add_le_add (ht.price 0 0) (ht.price 1 1)) (ht.price 2 2)

theorem Local.prepared {c : Costs F.ν} {Λ : Shell F.ν B κ}
    (h : Local F u U₀ L c) (hw : F.PairWindow Λ w α ξ v C p j)
    (hu : v ≤ u) (hl : L ≤ J) :
    Count.Prepared (exp F.t) u J (κ.cost*exp (-(κ.c*w))) F.A F.defect := by
  have ht := h.laws.place.aperture
  have hg := hw.chain u ⟨hu,ht.2⟩ u ⟨le_rfl,by linarith only [ht.1]⟩
  exact {hg.prepared with price := h.price.trans hl}

structure Layout (a : Record ν B κ) : Prop where
  source : 0 ≤ B
  mesh : 1 ≤ a.A
  edge : Edge a.A
  mixed : Mixed a.A
  slope : Slope ν a.H
  screen : Shield.Separation a.Z a.m
  exterior : Screening ν a.p a.C a.k a.n
  polar : PolarPrice κ a.polar
  fee_pos : 0 < a.fee
  fee : uniformFee a.Λ a.fee
  scalar : a.L ≤ 64^4*κ.cost*a.fee
  large : 1+8*B*(1+a.Λ.K) ≤ a.price
  count : a.c.first a.L+(3+a.H) ≤ a.price

theorem Layout.budget (h : Layout a) (hi : 1 ≤ s.size i) :
    s.size i+8*B*(1+a.Λ.K) ≤ a.budget s i ∧ a.price ≤ a.budget s i ∧
    a.L ≤ a.scalar s i := by
  have hb := h.source
  have hk := a.Λ.edge_pos
  have hc := κ.cost_pos
  have hf := h.fee_pos
  have hp : 0 ≤ 8*B*(1+a.Λ.K) := by positivity
  have ha : 0 ≤ a.price := by linarith only [h.large,hp]
  refine ⟨?_,le_mul_of_one_le_right ha hi,h.scalar.trans (le_mul_of_one_le_right (by positivity) hi)⟩
  unfold Record.budget
  linarith only [mul_le_mul_of_nonneg_right h.large (zero_le_one.trans hi),
    le_mul_of_one_le_right hp hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
