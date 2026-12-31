module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Mask
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree

/-! Remove disjoint annuli on the coarse lattice. Every summand depends on at most one deletion flag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}

def maskedBulk (f : Word X s → ℝ) (r : ℕ) (R : Finset (Fin (d+1))) (V : Finset Site)
    (x : Word X N) :=
  ∑ v ∈ V, if Ring.keep 0 r R v then placed f N v x else 0

theorem maskedBulk_degree (f : Word X s → ℝ) (r N d : ℕ) (V : Finset Site) :
    Degree 1 (fun R : Finset (Fin (d+1)) => (maskedBulk f r R V : Word X N → ℝ)) := by
  let g (v : Site) (R : Finset (Fin (d+1))) (x : Word X N) :=
    if Ring.keep 0 r R v then placed f N v x else 0
  have hg (v : Site) (_ : v ∈ V) : Degree 1 (g v) := by
    by_cases hv : ∃ i : Fin (d+1), Ring.mark 0 r i.val v
    · obtain ⟨i,hi⟩ := hv
      have hs (R : Finset (Fin (d+1))) : Ring.keep 0 r R v ↔ i ∉ R := by
        refine ⟨fun h e => h i e hi,fun h j hj hm => h ?_⟩
        rwa [Fin.ext (Ring.disjoint hi hm)]
      refine Degree.basic {i} (by simp) ?_
      intro R S h
      funext x
      simp only [g,hs,h i (mem_singleton_self _)]
    refine Degree.basic ∅ (by simp) ?_
    intro R S _
    have he (T : Finset (Fin (d+1))) : Ring.keep 0 r T v := fun i _ hi => hv ⟨i,hi⟩
    funext x
    simp only [g,ite_eq_left (he R),ite_eq_left (he S)]
  have he : (fun R => ∑ v ∈ V, g v R) =
      fun R => (maskedBulk f r R V : Word X N → ℝ) := by
    funext R x
    rw [Finset.sum_apply]
    rfl
  rw [← he]
  exact Degree.sum _ g hg

theorem maskedBulk_empty (f : Word X s → ℝ) (r a N d : ℕ) :
    (maskedBulk f r (∅ : Finset (Fin (d+1))) (box a) : Word X N → ℝ) = bulk a f := by
  funext x
  simp [maskedBulk,Ring.keep,bulk]

theorem maskedBulk_bound (hw : Within P a) (hf : ∀ x, |f x| ≤ P.H^i)
    {V : Finset Site} (hV : V ⊆ box a) (x : Word X N) :
    |maskedBulk f r R V x| ≤ P.H^(i+1) := by
  have hv : (V.card:ℝ) ≤ P.H := (Nat.cast_le.mpr (card_le_card hV)).trans hw.volume
  refine P.sum_bound _ hv fun v _ => ?_
  split
  · exact placed_bound (P.pow_pos _).le hf _ _ x
  rw [abs_zero]
  exact (P.pow_pos _).le

theorem maskedBulk_split (f : Word X s → ℝ) (r : ℕ) (R : Finset (Fin (d+1)))
    (h : m ≤ a) :
    (maskedBulk f r R (box a) : Word X N → ℝ) =
      maskedBulk f r R (box m) + maskedBulk f r R (box a \ box m) := by
  funext x
  rw [Pi.add_apply,add_comm]
  exact (sum_sdiff (box_subset h)).symm

theorem maskedBulk_inside (f : Word X s → ℝ) (r : ℕ) (R : Finset (Fin (d+1))) (h : m+s ≤ n) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box n) (maskedBulk f r R (box m)) := by
  intro x y e
  refine sum_congr rfl fun v hv => ?_
  split
  · exact placed_reads hv h f x y e
  rfl

theorem maskedBulk_outside (f : Word X s → ℝ) {u : Fin (d+1)} (hu : u ∈ R)
    (h : s ≤ Ring.radius r u.val) :
    Outside (7*Ring.radius r u.val)
      (maskedBulk f r R (box a \ box (Ring.radius r u.val)) : Word X N → ℝ) := by
  intro x y e
  refine sum_congr rfl fun v hv => ?_
  by_cases hb : Ring.keep 0 r R v
  · rw [ite_eq_left hb,ite_eq_left hb]
    refine placed_outside f (fun hi => hb u hu ?_) x y e
    have hz (j : ℕ) : Recovery.Layer.Band.Tree.combine j 0 = j := Nat.mul_one j
    rw [Ring.mark,hz,hz]
    exact ⟨box_subset (by omega) hi,(mem_sdiff.mp hv).2⟩
  simp only [ite_eq_right hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
