module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick.Order
import Mathlib.Tactic.Linarith

/-! Each selected row supplies one increasing list of localized, rare tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick

open Critical MeasureTheory Finset
open QFTInfra.Foundation (Point)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open Radial.Magnetic.Word.Restore.Product (Position Spot Wide reach reach_pos reach_le)
open scoped Classical

local notation "Φ" => Field 2

variable {I : Type} {d : I → ℕ} {S : Finset (Position d)} {t : ℝ}
    {p : I → Spot} {R : Position d → Spacing} {f : Position d → Φ → ℝ}

theorem growth (ht : 4 ≤ t) (hp : ∀ z, (R z).val = 10*Radial.Magnetic.Word.Restore.Product.reach p d t z)
    (i : ↥(active S)) (j : ℕ) (hj : j+1 < (row S i.val).card) :
    t * (R (pick i j)).val ≤ (R (pick i (j+1))).val := by
  have hm : Antitone ((p i.val).size t) := by
    refine antitone_nat_of_succ_le fun k => ?_
    linarith only [(p i.val).shorter ht k,(p i.val).size_pos ht (k+1)]
  have hq : (index i (j+1)).val+1 ≤ (index i j).val := successive i j hj
  rw [hp,hp]
  change t * (10 * (p i.val).size t ((index i j).val+1)) ≤
    10 * (p i.val).size t ((index i (j+1)).val+1)
  rw [mul_left_comm,← (p i.val).next ht]
  exact mul_le_mul_of_nonneg_left (hm hq) (by norm_num)

structure Sweep (t : ℝ) (p : I → Spot) (R : Position d → Spacing)
    (S : Finset (Position d)) (f : Position d → Φ → ℝ) : Prop where
  scale : 100 ≤ t
  mesh : ∀ z, (R z).val = 10*Radial.Magnetic.Word.Restore.Product.reach p d t z
  localize : ∀ z ∈ S, Measurable[info (region (R z) ∩ beyond 0 ((R z).val/8))] (f z)
  range : ∀ z ∈ S, ∀ ω, f z ω ∈ Set.Icc (0:ℝ) 1

def Sweep.series (h : Sweep t p R S f) (i : ↥(active S)) : Strip t where
  count := (row S i.val).card
  positive := present i
  radius j := R (pick i j)
  test j := f (pick i j)
  growth := growth (by linarith only [h.scale]) h.mesh i
  annular j _ := h.localize _ (selected i j)
  range j _ := h.range _ (selected i j)

theorem Sweep.few (h : Sweep t p R S f) {μ : FieldLaw 2} {η : ℝ}
    (hf : ∀ z ∈ S, (∫ ω, f z ω ∂μ.toMeasure) ≤ η) (i : ↥(active S)) :
    Rare μ (h.series i) η :=
  fun j _ => hf _ (selected i j)

theorem Sweep.separated (h : Sweep t p R S f) (hw : Wide p) :
    Pairwise fun i j : ↥(active S) => 30 *
      (((h.series i).radius ((h.series i).count-1)).val +
       ((h.series j).radius ((h.series j).count-1)).val) <
        Critical.Interaction.radius ((p i.val).x - (p j.val).x) := by
  have ht : 4 ≤ t := by linarith only [h.scale]
  have hs (i : ↥(active S)) (j : ℕ) :
      10 * ((h.series i).radius j).val ≤ (p i.val).R := by
    change 10 * (R (pick i j)).val ≤ _
    rw [h.mesh,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by linarith only [h.scale] : 10*10 ≤ t)
      (Radial.Magnetic.Word.Restore.Product.reach_pos p ht (pick i j)).le).trans (Radial.Magnetic.Word.Restore.Product.reach_le p ht (pick i j))
  intro i j hij
  linarith only [hs i ((h.series i).count-1),hs j ((h.series j).count-1),
    hw.centers i.val j.val (fun he => hij (Subtype.ext he)),(p i.val).start,(p j.val).start]

theorem Sweep.product (h : Sweep t p R S f) (ω : Φ) :
    (∏ i, history (h.series i).test ((h.series i).count-1)
      (Letter.Packet.Field.Annulus.move (p i.val).x ω)) =
    ∏ z ∈ S, f z (Letter.Packet.Field.Annulus.move (p z.1).x ω) := by
  let g (z : Position d) := f z (Letter.Packet.Field.Annulus.move (p z.1).x ω)
  refine Eq.trans ?_ (combined S g)
  refine prod_congr rfl fun i _ => ?_
  rw [history,Nat.sub_add_cancel (h.series i).positive]
  exact scanned i g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick
end
