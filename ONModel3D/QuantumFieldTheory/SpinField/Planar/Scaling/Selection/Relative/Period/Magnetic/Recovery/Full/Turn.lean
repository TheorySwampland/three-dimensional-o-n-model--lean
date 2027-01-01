module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Alphabet

/-! Rotate a local measure and its tested exterior at the same time. Only legality of each joined graph is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet)
open Slot (Mass point)
open Initial (Tested)
open Initial.Place (Valid)
open Mark.Orbit (push pull permute polarity)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Signed)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ} {n : ℕ} {η : Wide}
    {P : Probes n F u} {R : Family → Jet ℂ n}

def Signs (F : Network.Flow.Frame κ) (R : Family → Jet ℂ n) : Prop :=
  ∀ (g : Signed (Fin 2)) (w : Family), Valid F w → polarity g w • R (permute g w) = R w

variable (g : Signed (Fin 2))

theorem permute_join (v w : Family) : permute g (join v w) = join (permute g v) (permute g w) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Mark.Orbit.changeItem g (Fin.append v.2 w.2 i) =
    Fin.append (Mark.Orbit.changeItem g ∘ v.2) (Mark.Orbit.changeItem g ∘ w.2) i
  cases i using Fin.addCases <;> simp

theorem polarity_join (v w : Family) : polarity g (join v w) = polarity g v * polarity g w := by
  rw [polarity,join,Fin.prod_univ_add (a := v.1) (b := w.1)]
  simp only [Fin.append_left,Fin.append_right,polarity]

theorem test_smul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Values n (X →L[ℝ] ℝ)) (s : ℝ) (x : X) :
    testAt T (s • x) = s • testAt T x := by
  simp only [testAt,evaluate,ContinuousLinearMap.apply_apply,map_smul,_root_.smul_apply,smul_eq_mul,
    Finset.smul_sum,smul_smul]

variable (h : Chart η P R) (hs : Signs F R)
    {O : Family} (ho : ∀ w : Slot.Local F u, Valid F (join O w.val))

include h hs ho

theorem turn_test (Y : Mass F u) :
    testAt (P (permute g O)) (push g Y) = polarity g O • testAt (P O) Y := by
  have ha : Normal (tests F u) (fun X => testAt (P (permute g O)) (push g X)) := by
    intro l
    obtain ⟨a,ha,he⟩ := normal_test (h.normal (permute g O)) l
    obtain ⟨B,hB⟩ := (show Tested a from ha)
    exact ⟨(N.eval (Slot.Local F u)).flip (Mark.Orbit.pull g B),show Tested _ from ⟨_,fun _ => rfl⟩,
      fun x => (he _).trans (hB _)⟩
  have hb : Normal (tests F u) (fun X => polarity g O • testAt (P O) X) := by
    intro l
    obtain ⟨a,ha,he⟩ := normal_test (h.normal O) l
    exact ⟨polarity g O • a,(tests F u).smul_mem _ ha,fun x => by rw [map_smul,he]; rfl⟩
  refine congrFun (ha.ext hb (points F u η) fun w => ?_) Y
  have he := hs g _ (ho w)
  rw [polarity_join,permute_join] at he
  have hp : polarity g O * polarity g O = 1 := by
    rw [← sq,← sq_abs,Mark.Orbit.abs_polarity,one_pow]
  rw [Mark.Orbit.push_point,test_smul,h.point_eq,h.point_eq,← he,smul_smul,
    ← mul_assoc,hp,one_mul]
  rfl

theorem turn (V : Values n (Mass F u)) :
    pair (P (permute g O)) (fun j => push g (V j)) = polarity g O • pair (P O) V := by
  rw [pair_sum,pair_sum,Finset.smul_sum]
  exact sum_congr rfl fun j _ => by rw [turn_test g h hs ho,smul_mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
