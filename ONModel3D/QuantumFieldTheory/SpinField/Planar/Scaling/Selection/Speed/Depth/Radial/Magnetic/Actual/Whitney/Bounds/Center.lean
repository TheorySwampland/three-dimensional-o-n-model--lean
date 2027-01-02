module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Extensive
import Mathlib.Tactic.Positivity

/-! Translate every child layer to its own likelihood window before comparing it with the common box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Chain.Scale.Report.Gain.Carrier (sharpen sharp_translate translated_mean
  energy_change sharp_sum_prod word_moment)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change)
open Reverse (Test normAt)
open Update (central)
open StatisticalMechanics

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {y : ℝ} {a J : ℕ}
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)

include hp hq

theorem child (hP : Homogeneous p) (hQ : Homogeneous q)
    {u : Site} (h : StatisticalMechanics.move u (box r) ⊆ box N)
    (hJ : 0 < J) (hd : Chain.Scale.Report.distance (2*J) a p q ≤ y) (hk : 0 < k)
    (H : Layers A) :
    (table q hq (box N)).mean (fun x =>
      |sharp p q (box N) (H r ∘ crop h) x - sharpen p q H r (crop h x)|^k) ≤
      (4*3^J)*Real.sqrt ((table p hp (box r)).mean (fun x => |H r x|^(2*k))) *
        ((1+(N:ℝ))^a*y)^J := by
  let F (x : ↥(StatisticalMechanics.move u (box r)) → A) := H r (x ∘ moveIndex u (box r))
  have hm : (table p hp (StatisticalMechanics.move u (box r))).mean (fun x => |F x|^(2*k)) =
      (table p hp (box r)).mean (fun x => |H r x|^(2*k)) :=
    translated_mean hP hp u (box r) (fun x => |H r x|^(2*k))
  have hs (x : ↥(StatisticalMechanics.move u (box r)) → A) :
      sharp p q (StatisticalMechanics.move u (box r)) F x = sharpen p q H r (x ∘ moveIndex u (box r)) :=
    sharp_translate hP hQ u (box r) (H r) x
  have ht := sharp_change hp hq h hJ hd hk F
  simp_rw [hs,hm] at ht
  exact ht

theorem central_change (hP : Homogeneous p) (hQ : Homogeneous q)
    (hδ : 0 < δ) (hf : Decays p (2*k) δ 1 H) (hk : 0 < k) (hJ : 0 < J)
    (hd : Chain.Scale.Report.distance (2*J) a p q ≤ y) (m s : ℕ) :
    (table q hq (box (combine s m))).mean (fun x =>
      |sharp p q (box (combine s m)) (central m s H) x - central m s (sharpen p q H) x|^k) ≤
      ((box m).card*((s+1:ℕ):ℝ))^k * ((4*3^J)*((1+(combine s m:ℝ))^a*y)^J) := by
  let T := ↥(range (s+1))
  have hs (j : T) : j.val ≤ s := Nat.lt_succ_iff.mp (mem_range.mp j.property)
  have h (v : ↥(box m)) (j : T) : StatisticalMechanics.move v.val (box j.val) ⊆ box (combine s m) :=
    move_inside v.property ((Nat.add_le_add_left (hs j) m).trans (child_room m s))
  let G (F : Layers A) (v : ↥(box m)) (j : T) := F j.val ∘ crop (h v j)
  have hy := (Chain.Scale.Report.distance_nonneg ..).trans hd
  have hc (v : ↥(box m)) (j : T) := child hp hq hP hQ (h v j) hJ hd hk H
  have hb (v : ↥(box m)) (j : T) :
      (table q hq (box (combine s m))).mean (fun x =>
        |sharp p q (box (combine s m)) (G H v j) x - G (sharpen p q H) v j x|^k) ≤
          (4*3^J)*((1+(combine s m:ℝ))^a*y)^J := by
    refine (hc v j).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) ?_) (by positivity))
    rw [word_moment hp _ _ (show 0 < 2*k by omega)]
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    rw [one_pow]
    exact pow_le_one₀ MeasureTheory.lpNorm_nonneg (hf.column hδ _)
  have he := sharp_sum_prod (p := p) hq hk (G H) (G (sharpen p q H)) hb
  simp only [T,Fintype.card_coe,card_range] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds
end
