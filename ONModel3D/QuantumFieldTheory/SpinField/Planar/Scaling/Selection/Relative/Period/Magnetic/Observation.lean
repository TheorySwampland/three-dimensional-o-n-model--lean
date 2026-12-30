module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Supremum
import Mathlib.Tactic.Positivity

/-! The normalized network field controls the measured period as well
as every coordinate of the magnetic table, with a common bound for
all labels at each fixed prefix. -/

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

variable {ι : Type} [Fintype ι] (b : Basis ι ℝ E)

/-- Read the response of the detector to one full period. -/
def observation (β : ℝ) (J : G ≃L[ℝ] E)
    (P : Network.Table.Map Ω → G →L[ℝ] E) (N : Network.Table.Map Ω → G →L[ℝ] G) :=
  Canonical.observation (T := fun _ => Network.Table.Map Ω) (fun a => o (a*β)) J
    (coordinate c hc hm β P) (field R β) N b

variable [CompleteSpace G]

theorem one_loss (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (o β)) (hj : P (o β) = J.toContinuousLinearMap)
    (hn : AnalyticAt ℝ N (o β)) :
    Selection.Scale.OneLoss (observation R b β J P N) := by
  obtain ⟨r,hr,k,hp',hy,hn'⟩ := strip_bounds R hβ hb hp hj hn
  exact Canonical.bound (T := fun _ => Network.Table.Map Ω) (fun a => o (a*β)) J
    (coordinate c hc hm β P) (field R β) N b hr hp' hy hn' (restricts R hβ hb)

section Reading

variable {Λ : Type}

def reading (y : Λ → List ι → ℂ) : Terminal.Observation ι (Option Λ × List ι) where
  seed x := x.1.elim 0 (fun z => y z x.2)
  shift x i := (x.1,x.2 ++ [i])
  row _ := (none,[])

omit [Fintype ι] in
theorem reading_append (y : Λ → List ι → ℂ) (z : Λ) (u w : List ι) :
    w.foldl (reading y).shift (some z,u) = (some z,u ++ w) := by
  induction w generalizing u with
  | nil => simp
  | cons i w ih =>
    rw [List.foldl_cons]
    change w.foldl (reading y).shift (some z,u ++ [i]) = _
    rw [ih,List.append_assoc,List.singleton_append]

omit [Fintype ι] in
theorem reading_bound {y : Λ → List ι → ℂ}
    (h : ∃ C > (0:ℝ), ∀ z, Shift.Estimate C (y z)) :
    Extension.Bounded (reading y) (fun z => (some z,[])) (fun _ => 1) := by
  obtain ⟨C,hC,h⟩ := h
  let f (w : List ι) := ((C^(w.length+1) * w.length.factorial : ℝ) : ℂ)
  have hf (w) : ‖f w‖ = C^(w.length+1) * w.length.factorial :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))
  intro v
  obtain ⟨D,hD,hd⟩ := Canonical.prepend hC (y := f) (fun w => (hf w).le) v
  refine ⟨D,hD,fun w z => ?_⟩
  rw [Extension.move,reading_append,List.nil_append,Complex.ofReal_one,one_mul]
  exact (h z (v ++ w)).trans ((hf _).symm.le.trans (hd w))

variable [MeasurableSpace Λ] {g : Network.Table.Map Ω → Network.Table.Map Λ}

def entry (β : ℝ) (J : G ≃L[ℝ] E)
    (P : Network.Table.Map Ω → G →L[ℝ] E)
    (g : Network.Table.Map Ω → Network.Table.Map Λ) (t : Λ) : List ι → ℂ :=
  Canonical.derivatives (T := fun _ => Network.Table.Map Ω) (fun a => o (a*β)) J
    (coordinate c hc hm β P) (field R β) b (fun x => (g x t : ℂ))

omit [CompleteSpace G] [Fintype ι] in
theorem entry_base (t : Λ) : entry R b β J P g t [] = (g (o β) t : ℂ) := by
  rw [entry,Canonical.initial,one_mul]

/-- The estimate is uniform over all emitted label coordinates. -/
theorem bounded (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (o β)) (hj : P (o β) = J.toContinuousLinearMap)
    (hg : AnalyticAt ℝ g (o β)) :
    Extension.Bounded (reading (entry R b β J P g)) (fun t => (some t,[])) (fun _ => 1) := by
  obtain ⟨r,hr,k,hp',hy,_⟩ := strip_bounds R hβ hb hp hj
    (N := fun _ => 0) analyticAt_const
  apply reading_bound
  exact Network.Table.estimate (T := fun _ => Network.Table.Map Ω) (fun a => o (a*β)) J
    (coordinate c hc hm β P) (field R β) b hr hp' hy (restricts R hβ hb)
    (g := g) (by rw [one_mul]; exact hg)

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
