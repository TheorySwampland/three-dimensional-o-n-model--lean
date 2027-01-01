module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Forest

/-! Each active branch uses a private draw. Summing out all labels at one intermediate level gives the product law for the next depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular)
open Selection.Return.Local
open scoped Classical Topology

open Full (Child)
open Letter (Pattern)

variable {A : Type} [Fintype A] {m d : ℕ} {l : ℝ} {D X : Finset Site}


variable (K : Channel (width m) A)

def chance : ∀ d, (Leaf m l d → A) → A → ℝ
  | 0,z,c => if z Fin.elim0 = c then 1 else 0
  | d+1,z,c => ∑ a : Child m l → A, Full.probability K c a *
      ∏ i, chance d (fun p => z (Fin.cons i p)) (a i)

def likelihood (l : ℝ) (d : ℕ) (z : Site → A) (t : Letter.Pattern A) :=
  ∏ i : ↥t.1, chance K (l := l) d (fun p => z (arrive i.val p)) (t.2 i)

def labelEquiv (m : ℕ) (l : ℝ) (D : Finset Site) (A : Type) :
    (↥(children m l D) → A) ≃ (↥D → Child m l → A) :=
  (Equiv.arrowCongr (sprout m l D).symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [Fintype A] in
theorem label_apply (a : ↥(children m l D) → A) (i : ↥D) (j : Child m l) :
    labelEquiv m l D A a i j = a (sprout m l D (i,j)) := rfl

theorem likelihood_step (t : Letter.Pattern A) (z : Site → A) :
    likelihood K l (d+1) z t = ∑ a : ↥(children m l t.1) → A,
      factors K t (covers_next m l t.1) a * likelihood K l d z ⟨_,a⟩ := by
  unfold likelihood
  simp only [chance,arrive_cons]
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (labelEquiv m l t.1 A) _ _ fun a => ?_
  rw [Finset.prod_mul_distrib]
  refine congrArg (_ * ·) ?_
  rw [← Fintype.prod_prod_type']
  symm
  refine Fintype.prod_equiv (sprout m l t.1) _ _ fun w => ?_
  exact rfl

theorem likelihood_initial [Nonempty A] (t : Letter.Pattern A)
    (h : t.1 ⊆ X) (z : ↥X → A) :
    likelihood K l 0 (extend z) t =
      if Meet.Reading.project h z = t.2 then 1 else 0 := by
  let p := Meet.Reading.project h z
  have he (i : ↥t.1) : extend z (arrive i.val (Fin.elim0 : Leaf m l 0)) = p i :=
    congrFun (extend_restrict h z) i
  simp only [likelihood,chance,he]
  by_cases hp : p = t.2
  · rw [ite_eq_left hp]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun hp i)
  rw [ite_eq_right hp]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
