module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Letter.Weight

/-! The same normalized insertion reads the magnetic table, the
scalar letter functions and the feedback matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Chart Set Filter Module
open Network.Flow (Response)
open scoped Topology

variable {Ω G E : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Network.Table.Map Ω} {ρ K β : ℝ}
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Network.Table.Map Ω → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    {N : Network.Table.Map Ω → G →L[ℝ] G}

variable {ι : Type} (b : Basis ι ℝ E) [CompleteSpace G]
    (hβ : 0 < β) (hb : β ≤ 1) (hp : AnalyticAt ℝ P (o β))
    (hj : P (o β) = J.toContinuousLinearMap)

include hβ hb hp hj in
theorem response_analytic (a v : ℝ) (ha : 0 < a) (hav : a < v) (hv : v ≤ 1) :
    AnalyticAt ℝ (response (T := fun _ => Network.Table.Map Ω) J
      (coordinate c hc hm β P) (field R β) v a) (o (a*β)) := by
  obtain ⟨r,hr,k,hp',hy,_⟩ := strip_bounds R hβ hb hp hj (N := fun _ => 0) analyticAt_const
  obtain ⟨_,_,_,_,h⟩ := Strip.control (T := fun _ => Network.Table.Map Ω)
    (fun a => o (a*β)) J (coordinate c hc hm β P) (field R β) hr hp' hy
  exact (h a v ha hav hv).analytic

def insertion : Direction ι (Network.Table.Map Ω) :=
  Direction.normalized b (restricts R hβ hb) (response_analytic R hβ hb hp hj)

theorem insertion_zero : (insertion R b hβ hb hp hj).point 0 = o β := by
  change o (1*β) = o β
  rw [one_mul]

theorem read_row {Λ : Type} {g : Λ → Network.Table.Map Ω → ℝ} {t : Λ}
    (hg : AnalyticAt ℝ (g t) (o β)) (w : List ι) :
    rowValue R b β J P g t w = Complex.ofReal ((insertion R b hβ hb hp hj).read 0 (g t) w) := by
  have ha : AnalyticAt ℝ (g t) ((insertion R b hβ hb hp hj).point 0) := by
    rw [insertion_zero]
    exact hg
  exact (Direction.derivatives_eq b (restricts R hβ hb) (response_analytic R hβ hb hp hj)
    ((Complex.ofRealCLM.analyticAt _).comp ha) w).trans
      ((insertion R b hβ hb hp hj).read_linear ha Complex.ofRealCLM w)

theorem read_entry {Λ : Type} [MeasurableSpace Λ] {g : Network.Table.Map Ω → Network.Table.Map Λ}
    (hg : AnalyticAt ℝ g (o β)) (t : Λ) (w : List ι) :
    entry R b β J P g t w = Complex.ofReal ((insertion R b hβ hb hp hj).read 0 (fun x => g x t) w) :=
  read_row (g := fun u x => g x u) (t := t) R b hβ hb hp hj
    (((Network.Table.eval t).analyticAt _).comp hg) w

variable [Fintype ι]

def realRow (J : G ≃L[ℝ] E) (P : Network.Table.Map Ω → G →L[ℝ] E)
    (N : Network.Table.Map Ω → G →L[ℝ] G) (i j : ι) (x : Network.Table.Map Ω) : ℝ :=
  b.equivFunL (P x (N x (back J (P x) (b j)))) i

include hp hj in
theorem realRow_analytic (hn : AnalyticAt ℝ N (o β)) (i j : ι) :
    AnalyticAt ℝ (realRow b J P N i j) (o β) := by
  let L := (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  exact (L.analyticAt _).comp (((ContinuousLinearMap.apply ℝ E (b j)).analyticAt _).comp
    (analytic_comp (analytic_comp hp hn) ((Strip.back_analytic J).comp_of_eq hp hj)))

theorem register_eq (hn : AnalyticAt ℝ N (o β)) :
    observation R b β J P N = Canonical.register
      (fun i j w => Complex.ofReal ((insertion R b hβ hb hp hj).read 0 (realRow b J P N i j) w)) := by
  unfold observation Canonical.observation
  congr 1
  funext i j w
  have he : Canonical.entry (T := fun _ => Network.Table.Map Ω)
      J (coordinate c hc hm β P) N b i j = fun x => (realRow b J P N i j x : ℂ) := by
    funext x
    simp only [Canonical.entry,feedback,coordinate,Function.comp_apply,one_mul,
      Network.Table.relax_self]
    rfl
  rw [he]
  exact read_row (g := fun j => realRow b J P N i j) (t := j) R b hβ hb hp hj
    (realRow_analytic b hp hj hn i j) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
