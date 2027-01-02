module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Handoff.Assets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Centered.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Measure the correction at each earlier shell separately. Each summand contains one projected crest and one complete front template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Network
open Network.Flow (Frame Sphere Fit Tuning Hulled Legal)
open Flow.Mark (Book Space Leg token)
open WordJet (Direction testNorm)
open QFTInfra.Foundation (Point radius)
open Reconcile.Dynamic (dual state)
open scoped Classical Matrix Topology

variable {κ : Type} {F : Frame κ} {q g : Sphere} {N : Tuning κ} {v : Flow.Family}
    {n k j m P : ℕ} {b : Book κ} {L : Space Direction →ₗ[Direction] Direction}

open Flow.Mark.Book (sphere)
open Current.Price (Comparison)
open Real (exp)
variable [Fintype κ] [DecidableEq κ]
    {W H E Z A D : ℝ} {T : ℕ} {X : Space Direction}
    {U : Space Direction →ₗ[Direction] Direction}

def loss (F : Frame κ) (H : ℝ) :=
  Fintype.card κ * (Fintype.card κ * (H*(Cost.weight F*H)) * Cost.weight F)

omit [DecidableEq κ] in
theorem front (he : F.ends = b.ends) (hE : 0 ≤ E)
    (ht : ∀ d : Fin F.ends.count, testNorm k 1
      (U (Flow.Mark.word Direction ((F.ends.inner d).at F.ends.unit g))) ≤ E) (i : κ) :
    testNorm k 1 (U (b.front Direction g i)) ≤ Cost.weight F * E := by
  rw [Flow.Joint.Density.Wall.front he,map_sum]
  have hv (j : Fin F.ends.count) :
      U (algebraMap ℝ Direction (F.ends.right i j) • Flow.Mark.word Direction ((F.ends.inner j).at F.ends.unit g)) =
        F.ends.right i j • U (Flow.Mark.word Direction ((F.ends.inner j).at F.ends.unit g)) := by
    rw [map_smul,smul_eq_mul,Algebra.smul_def]
  simp_rw [hv]
  exact Cost.weighted (Cost.right F i) hE ht

theorem correction (he : F.ends = b.ends) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hv : ∀ n < T, ∀ i j, testNorm k 1 (dual b L (sphere F.ratio g n) i j) ≤ H)
    (hc : ∀ n < T, ∀ i, testNorm k 1 (crest F b L (dual b L) g X n i) ≤ Cost.weight F * H)
    (ht : ∀ n < T, ∀ d : Fin F.ends.count, testNorm k 1
      (U (Flow.Mark.word Direction ((F.ends.inner d).at F.ends.unit (sphere F.ratio g n)))) ≤ E) :
    testNorm k 1 (U (Touch.through F b L (dual b L) g T X - X)) ≤ T * (loss F H*E) := by
  have hw := zero_le_one.trans (Cost.one F)
  have hs : 0 ≤ loss F H := by unfold loss; positivity
  have heq := Centered.correction_sum F b L (dual b L) g X 0 T
  simp only [Centered.correction,zero_smul,sub_zero,← Centered.crest_sub] at heq
  rw [heq,map_neg,map_neg_eq_map,map_sum]
  refine Measured.count (mul_nonneg hs hE) (card_range T).le fun n hn => ?_
  have hn' := mem_range.mp hn
  rw [map_sum,loss,mul_assoc (Fintype.card κ:ℝ) _ E]
  refine Measured.count (by positivity) (card_univ (α := κ)).le fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_assoc _ (Cost.weight F) E]
  refine (map_mul_le_mul ..).trans (mul_le_mul ?_ (front he hE (ht n hn') i)
    (apply_nonneg ..) (by positivity))
  rw [Matrix.mulVec,dotProduct]
  refine Measured.count (by positivity) (card_univ (α := κ)).le fun j _ => ?_
  exact (map_mul_le_mul ..).trans (mul_le_mul (hv n hn' i j) (hc n hn' j) (apply_nonneg ..) hH)

theorem through (he : F.ends = b.ends) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hv : ∀ n < T, ∀ i j, testNorm k 1 (dual b L (sphere F.ratio g n) i j) ≤ H)
    (hc : ∀ n < T, ∀ i, testNorm k 1 (crest F b L (dual b L) g X n i) ≤ Cost.weight F * H)
    (ht : ∀ n < T, ∀ d : Fin F.ends.count, testNorm k 1
      (U (Flow.Mark.word Direction ((F.ends.inner d).at F.ends.unit (sphere F.ratio g n)))) ≤ E)
    (hx : testNorm k 1 (U X) ≤ E) :
    testNorm k 1 (U (Touch.through F b L (dual b L) g T X)) ≤ (T*loss F H+1)*E := by
  conv_lhs =>
    rw [← sub_add_cancel (Touch.through F b L (dual b L) g T X) X,map_add]
  rw [add_mul,mul_assoc,one_mul]
  exact (map_add_le_add ..).trans (add_le_add (correction he hE hH hv hc ht) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
