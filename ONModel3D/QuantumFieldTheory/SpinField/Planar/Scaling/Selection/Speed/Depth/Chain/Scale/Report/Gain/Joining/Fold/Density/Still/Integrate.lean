module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Select

/-! Integrate the unused private records before applying any second test. The identity holds for scalar charges and formal readouts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Critical Reference
open Meet.Reading (project)
open Meet.Erase (inputs)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] {m j k g N : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {U : Set Site}
    {B r ε δ : ℝ}

def pick (E : Finset (Survey.Index w)) (o : Survey.Record Y w A) :
    Selected Y w A E := fun i => o i.val

set_option maxHeartbeats 1000000 in
theorem integrate {R : Type} [CommSemiring R] (φ : ℝ →+* R)
    (h : Survey.sites K Y w ⊆ S) (E : Finset (Survey.Index w))
    (x : ↥S → A) (f : Selected Y w A E → R) :
    ∑ o, φ ((channel h).prob x o) * f (pick E o) =
      ∑ o, φ ((selected h E).prob x o) * f o := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ E)
    (fun i => ↥(Y (w.get i)).2 → A)
  let M := Kernel.independent fun i : {i // i ∉ E} => gate h i.val
  have hp (o : Survey.Record Y w A) : (channel h).prob x o =
      (selected h E).prob x (e o).1 * M.prob x (e o).2 := by
    change (∏ i, (gate h i).prob x (o i)) =
      (∏ i : ↥E, (gate h i.val).prob x (o i.val)) *
        ∏ i : {i // i ∉ E}, (gate h i.val).prob x (o i.val)
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ E)]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact prod_congr (Finset.ext fun _ => by simp only [mem_univ]) fun _ _ => rfl
    exact prod_congr (Finset.ext fun _ => by simp only [mem_univ]) fun _ _ => rfl
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  have hh (v : ∀ i : {i // i ∉ E}, ↥(Y (w.get i.val)).2 → A) :
      pick E (e.symm (u,v)) = u :=
    congrArg Prod.fst (e.apply_symm_apply (u,v))
  simp only [hp,e.apply_symm_apply,hh,map_mul,← sum_mul,← mul_sum,← map_sum,M.total,
    map_one,mul_one]

theorem selected_mass (Q : Model (↥S → A)) (h : Survey.sites K Y w ⊆ S)
    (E : Finset (Survey.Index w)) (f : Selected Y w A E → ℝ) :
    ∑ o, Q.charge (channel h) o * f (pick E o) =
      ∑ o, Q.charge (selected h E) o * f o := by
  simp only [Model.charge,Model.mass,sum_mul,mul_assoc]
  rw [sum_comm,sum_comm (s := (univ : Finset (Selected Y w A E)))]
  exact sum_congr rfl fun x _ => by
    rw [← mul_sum,← mul_sum]
    exact congrArg (Q.base x * ·) (integrate (RingHom.id ℝ) h E x f)

theorem selected_report (h : Survey.sites K Y w ⊆ S)
    (E : Finset (Survey.Index w)) (f : Selected Y w A E → Direction) :
    report (channel h) (fun o => f (pick E o)) = report (selected h E) f :=
  funext fun x => integrate C h E x f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
