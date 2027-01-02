module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Separate one real block expectation from the formal inverse used to normalize the lifted parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Critical Finset WordJet PowerSeries Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open Layout (point mark mesh height)
open Compare (fine coarse fineRead coarseRead fineSite coarseSite)
open TreeJet (Kernel Model report)
open Exchange.Lift (view)
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i D k l : ℕ} {p : Site} {R ρ τ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {E : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {lab : Fin 2 → A → ℝ}


open TreeJet.Entry (sample support)
open Exchange.Lift (single at_site)

theorem one (z : Site) {S : Finset Site} (hz : support K (single z) ⊆ S)
    (g : A → ℝ) (v : Direction) (y : Site → A) :
    report (sample K (single z) hz) (at_site z (fun a => C (g a)*v)) (view S y) =
      C ((K.block {z} (view (K.support {z}) y)).mean
        (fun a => g (a ⟨z,mem_singleton_self _⟩))) * v := by
  rw [report,UniqueCFT.Report.Law.mean,map_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul,mul_assoc]
  rfl

theorem separate (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (z : κ) (w : (b.outer z).support) :
    let a := Restore.Terminal.parent m (Layout.level F.ratio r i)
    Pairwise fun l u : Fin w.val.val.length =>
      Disjoint ({point 0 a (w.val.val.outer l)} : Finset Site)
        {point 0 a (w.val.val.outer u)} := by
  intro a l u hne
  have ht := h.plan.zone i hi
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (by have := ht.base; omega)
  have hm : 128 ≤ a.val * ρ.val := by
    rw [show a.val = (Layout.level F.ratio r i).val / width m by rfl,
      div_mul_eq_mul_div,le_div_iff₀ hw,mul_comm (Layout.level F.ratio r i).val]
    exact ht.margin.trans ht.thin
  have hh : ρ.val < dist (w.val.val.outer l) (w.val.val.outer u) := by
    rw [dist_eq_norm]
    have hh := (h.margin.outer z w l u hne).trans_le (Collision.Ring.radius_le_two_norm _)
    have hs : ρ.val ≤ ε :=
      (le_mul_of_one_le_left ρ.property.le (by norm_num : (1:ℝ) ≤ 64)).trans h.spread
    linarith only [hh,hs]
  rw [Finset.disjoint_singleton]
  intro he
  have hx := Layout.point_pair 0 a (w.val.val.outer l) (w.val.val.outer u)
  rw [he,dist_self] at hx
  linarith only [hm,hx,mul_lt_mul_of_pos_left hh a.property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
