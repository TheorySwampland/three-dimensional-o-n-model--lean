module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rectangular differences between near sites may be computed on
the translated window. Distant differences are exponentially small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

open Real (exp)
variable {N s k : ℕ} {M d D : ℝ} {u v : Site} {W : Finset Site}

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

variable {p : Law (Word F N)} {q : Law (Word F s)} {z : Site}

def tile (G : Book F U) (p : Law (↥V → F)) (μ ρ : Schedule) (u v : Site)
    (x : ↥V → F × U) := μ.cross ρ V u v (G V p x V)

def tileError (k s : ℕ) (M d D : ℝ) := (1+8*M)*((1+2*D)*exp (-(d/k*s)))

theorem tileError_nonneg (k s : ℕ) (hM : 0 ≤ M) (d : ℝ) (hD : 0 ≤ D) :
    0 ≤ tileError k s M d D := by unfold tileError; positivity

theorem Track.tile_near (t : Track A r K b G) (he : LocalEntries G p K d D)
    (hk : 0 < k) (hD : 0 ≤ D) (hw : Window N s (z+u) (move z (box s)))
    (hp : Image p q (Balance.crop hw.2.2.2.2.1)) (hu : u ∈ box s) (hv : v ∈ box s)
    (hM : 0 ≤ M) (hb : ∀ x W S, |G (box N) p x W S| ≤ M) (μ ρ : Schedule) :
    Moment (tape p K) k (tileError k s M d D)
      (fun x => tile G p μ ρ (z+u) (z+v) x - tile G q μ ρ u v (Balance.crop hw.2.2.2.2.1 x)) := by
  have h := hw.2.2.2.2.1
  have ha : z+u ∈ move z (box s) := (mem_move z u).mpr hu
  have hc : z+v ∈ move z (box s) := (mem_move z v).mpr hv
  have hx (x : Word (F × U) N) :
      tile G q μ ρ u v (Balance.crop h x) =
        μ.cross ρ (move z (box s)) (z+u) (z+v) (G (box N) p x (move z (box s))) :=
    (μ.translate_cross ρ hu hv z (t.crop hp x)).symm
  refine Moment.of_mean hk (by positivity) (by positivity) (fun x => ?_) ?_
  · rw [hx,tile]
    exact (abs_sub _ _).trans ((add_le_add
      (μ.cross_bound ρ (h ha) (h hc) (hb x (box N)))
      (μ.cross_bound ρ ha hc (hb x (move z (box s))))).trans_eq (by ring))
  have hi := LocalEntries.entry he hD hw (h hc) μ ρ
  have hh (x : Word (F × U) N) := Restricted.entry (t.restricted p x) μ ρ h ha hc
  simp only [hh,← hx] at hi
  exact hi.trans (root_decay hk (by positivity) d s)

theorem Track.tile_far (t : Track A r K b G) (he : LocalEntries G p K d D)
    (hk : 0 < k) (hD : 0 ≤ D) (hw : Window N s u W) (hv : v ∈ box N) (hnot : v ∉ W)
    (hM : 0 ≤ M) (hb : ∀ x W S, |G (box N) p x W S| ≤ M) (μ ρ : Schedule) :
    Moment (tape p K) k (tileError k s M d D) (tile G p μ ρ u v) := by
  have hu := hw.2.2.2.2.1 hw.2.2.2.1
  refine Moment.of_mean hk (by positivity) (by positivity) (fun x => ?_) ?_
  · exact (μ.cross_bound ρ hu hv (hb x (box N))).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) hM)
  have hi := LocalEntries.entry he hD hw hv μ ρ
  have hh (x : Word (F × U) N) := Restricted.absent (t.restricted p x) μ ρ hu hv hnot
  simp only [hh,sub_zero] at hi
  exact hi.trans (root_decay hk (by positivity) d s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
