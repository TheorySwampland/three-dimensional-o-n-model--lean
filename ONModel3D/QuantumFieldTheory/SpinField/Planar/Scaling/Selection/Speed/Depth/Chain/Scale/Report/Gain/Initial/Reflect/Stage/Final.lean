module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stage.Course
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Terminal
import Mathlib.Tactic.Linarith

/-! From the last stage of a triangular array to the thin ring bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Stage

open MeasureTheory Reference Carrier Readout
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Real (sqrt)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {x y : Layer A} {v : Parameters}
    {K M m r t R : ℕ} {θ ζ U : ℝ} {X Y : Level K}
    {j : Fin (K^2+1)} {e : Bool × Bool} {z : Site}
    {n B : ℕ}

/-- Geometry of the smaller table used for the final comparison. -/
structure Region (v : Parameters) (m : ℕ) {K : ℕ} (X : Level K) (r n R : ℕ) : Prop where
  room : r + m + 2 * X.bands.span * (2*K) + 2 * X.bands.span * (2*K) ≤ n
  outer : n + (X.bands.span + m) ≤ R
  inside : n ≤ v.n

/-- The same statistic gives the signed identity on this smaller table. -/
def Frame.SignedRing (F : Frame v β x m r R θ) (a b c : ℕ) : Prop :=
  ∃ η E : ℝ, Signed x.p x.q m a b c 2 θ (signedSum F.T b) η E ∧ η ≤ v.d ∧ E ≤ v.d^v.a

theorem Frame.end_cost {a b c : ℕ} (F : Frame v β x m r R θ)
    (h : Fits v m r R t X) (hr : Region v m X a b c) (hF : F.Priced X U)
    (hU : 0 ≤ U) (z : Site) (hz : z ∈ box b) (j : Fin (K^2+1)) (e : Bool × Bool) :
    both x.p x.q (box c) (occurs x.p x.q F.T θ (sqrt v.d) (4*v.d^X.exponent) X.bands z j e) ≤
      2*v.C*U := by
  have he : moveBox z (box (X.bands.edge j+m)) ⊆ box c :=
    fun _ hi => Critical.Cut.box_subset
      ((Nat.add_le_add_left (Nat.add_le_add_right (X.bands.bound j) m) b).trans hr.outer)
      (Carrier.translated_box_mem hz hi)
  have hs : Represents
      (flag (occurs x.p x.q F.T θ (sqrt v.d) (4*v.d^X.exponent) X.bands z j e : Set (Word A c)))
      (F.test X j e ∘ Reference.shift z) := signal_represents he
  have hf := F.read X j e
  rw [hs.both_eq,Readout.total,hf.expect_shift F.base.hp,hf.expect_shift F.base.hq]
  have hh := zero_le_one.trans v.rates.cuts
  have hc : v.H ≤ v.C :=
    (le_self_pow₀ v.rates.cuts (by decide)).trans v.rates.cube
  have hl := (F.base.first.mean hf (h.margin j).inner).trans
    (mul_le_mul_of_nonneg_left (hF j e).1 hh)
  have hq := (F.base.second.mean hf (h.margin j).inner).trans
    (mul_le_mul_of_nonneg_left (hF j e).2 hh)
  linarith only [hl,hq,mul_le_mul_of_nonneg_right hc hU]

theorem finish {g ε C : ℝ} {K B : ℕ} (hg : 0 < g) (hg' : g ≤ 1/40)
    (hε : 0 < ε) (hC : 0 ≤ C) (hB : 1 ≤ B) :
    ∃ δ > (0:ℝ), ∀ {v : Parameters}, v.g = g → v.C = C → v.d ≤ δ →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {β : Group3 →* Equiv.Perm A} {n m r t R M a b c : ℕ} {θ ζ : ℝ}
        {Z : ℕ → Layer A} (h : Course v K B M n m r t R ζ), Plan A v K m t θ ζ →
        Region v m (h.level n) a b c → ∀ F : ∀ i, i ≤ n → Frame v β (Z i) m r R θ,
        (∀ i < n, Nonempty (Passage v M (Z i) (Z (i+1)))) →
        (F 0 (Nat.zero_le _)).SignedRing a b c → ∀ τ : ℝ, 0 ≤ τ → τ ≤ g/2 →
        let p := (Z 0).p
        let q := (Z 0).q
        Thin p q a c (ringEvent p q a c (v.d^(τ+ε)/4)) (v.d^τ/2) (v.d^(5*(B:ℝ))) := by
  obtain ⟨δ,hδ,_,ht⟩ := thin_of_tests (K := K) hg hg' hε (by linarith : 0 ≤ 2*C) hB
  refine ⟨δ,hδ,?_⟩
  intro v h₁ h₂ hd A _ _ _ _ β n m r t R M a b c θ ζ Z h hp hr F L hs τ hτ hτ'
  subst g C
  let G := F 0 (Nat.zero_le _)
  obtain ⟨η,E,he,hη,hE⟩ := hs
  have hroom := hr.room
  have hout := hr.outer
  have hV : ((box b).card:ℝ) ≤ 2*v.C*v.d^(-(1/10:ℝ)) :=
    ((Nat.cast_le.mpr (Finset.card_le_card (Critical.Cut.box_subset hr.inside))).trans
      hp.volume).trans (mul_le_mul_of_nonneg_right (by linarith only [v.rates.one])
        (Real.rpow_nonneg v.rates.pos.le _))
  have hsmall := v.rates.weaker (show 6*(B:ℝ) ≤ v.a by
    linarith only [h.rate,Nat.cast_nonneg (α := ℝ) B])
  have hfit := h.fits n le_rfl
  have hc := G.crowds hp hfit hr.inside (by omega : b+m ≤ c)
  refine ht _ v.rates.pos hd _ hτ hτ' G.base.pos G.base.pos' (by omega)
    hV hroom he hη (hE.trans hsmall) (hc.trans hsmall) ?_
  intro z hz j e
  have hh := G.end_cost hfit hr (h.iterate hp F L) (Real.rpow_nonneg v.rates.pos.le _) z hz j e
  rw [h.last] at hh
  exact hh

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
