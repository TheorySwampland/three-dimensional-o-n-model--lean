module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Atom


/-! Keep the finite ordinary words and their responses in one algebraic span. The same scalar weight then applies to the word and to its derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (L : Layout F u u k) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)

abbrev Joint (F : Network.Flow.Frame κ) (q u : ℝ) (n : ℕ) :=
  Mass F q × Values n (Mass F u)

def elements (v : ℝ) (P : Family → Jet ℂ n) (P₁ : Probes n F u)
    (D : Data n) (η : Wide) : Set (Joint F q u n) :=
  {z | ∃ x : Flow.Slot.Local F q, point η x = z.1 ∧ Atom v P P₁ D x z.2}

def space (v : ℝ) (P : Family → Jet ℂ n) (P₁ : Probes n F u)
    (D : Data n) (η : Wide) : Submodule ℝ (Joint F q u n) :=
  Submodule.span ℝ (elements v P P₁ D η)

theorem generated {x : Flow.Slot.Local F q} {Y : Values n (Mass F u)}
    (h : Atom v P P₁ D x Y) :
    (point η x,Y) ∈ space v P P₁ D η :=
  Submodule.subset_span (show (point η x,Y) ∈ elements v P P₁ D η from ⟨x,rfl,h⟩)

theorem finite {z : Joint F q u n} (h : z ∈ space v P P₁ D η) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → Flow.Slot.Local F q)
      (Y : Fin m → Values n (Mass F u)), (∀ i, Atom v P P₁ D (x i) (Y i)) ∧
        z = ∑ i, c i • (point η (x i),Y i) := by
  obtain ⟨m,c,g,rfl⟩ := Submodule.mem_span_set'.mp h
  have hh (i : Fin m) : ∃ x : Flow.Slot.Local F q,
      point η x = (g i).val.1 ∧ Atom v P P₁ D x (g i).val.2 := (g i).property
  choose x hx hy using hh
  exact ⟨m,c,x,fun i => (g i).val.2,hy,Finset.sum_congr rfl fun i _ => by rw [hx]⟩

variable {X W B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {m : Fin k → ℕ} (c : (i : Fin k) → Fin (m i) → ℝ)
    (z : (i : Fin k) → Fin (m i) → X)

theorem distribute (G : Fin k → X →L[ℝ] W)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => W) B) :
    f (fun i => G i (∑ j, c i j • z i j)) =
      ∑ t : ∀ i, Fin (m i), (∏ i, c i (t i)) • f (fun i => G i (z i (t i))) := by
  simp only [map_sum,map_smul,ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun t _ => f.map_smul_univ (fun i => c i (t i)) _

theorem distribute_slot (G : X →L[ℝ] W) (H : X →L[ℝ] W)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => W) B) (i : Fin k) :
    f (Function.update (fun j => G (∑ l, c j l • z j l)) i (H (∑ l, c i l • z i l))) =
      ∑ t : ∀ j, Fin (m j), (∏ j, c j (t j)) •
        f (Function.update (fun j => G (z j (t j))) i (H (z i (t i)))) := by
  have he (w : Fin k → X) :
      Function.update (fun j => G (w j)) i (H (w i)) =
        fun j => Function.update (fun _ => G) i H j (w j) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [he (fun i => ∑ j, c i j • z i j),distribute]
  exact Finset.sum_congr rfl fun t _ => by rw [he (fun i => z i (t i))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo
end
