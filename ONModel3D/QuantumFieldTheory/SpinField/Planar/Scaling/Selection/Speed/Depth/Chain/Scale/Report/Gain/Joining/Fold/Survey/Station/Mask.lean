module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Draw

/-! The one-site sampling rule uses only the local coarse record and the already revealed inner letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference
open Trace (Local shown symbol conditional)
open Radial.Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch tape weave)
open scoped Classical

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    {V I O W : Finset Site} {i : Site} {E : ℝ}

def write (i : Site) (x : Trace.Pattern F V) (a : F) : Trace.Pattern F V :=
  fun j => if j.val = i then a else x j

def look (I W : Finset Site) (z : Trace.Pattern C V × Trace.Pattern F V) :=
  Trace.nearby W (shown I (weave z.2 z.1))

theorem row_total {X Y Z : Type} [Fintype X] [Fintype Z] (p : Law X) (f : X → Y)
    (a : X → Z) (x : X) :
    ∑ b, conditional univ p.mass f a (f x) b = 1 :=
  Trace.conditional_total (fun y _ => p.positive y) (mem_image_of_mem f (mem_univ x)) a

def draw (p : Law (Trace.Pattern (F × C) V)) (i : Site) (I W : Finset Site) :
    Kernel (Trace.Pattern C V × Trace.Pattern F V) F where
  mass z := conditional univ p.mass (Trace.nearby W ∘ shown I) (symbol i) (look I W z)
  nonneg _ _ := div_nonneg
    (sum_nonneg fun x _ => (p.positive x).le) (sum_nonneg fun x _ => (p.positive x).le)
  one z := row_total p (Trace.nearby W ∘ shown I) (symbol i) (weave z.2 z.1)

theorem draw_same (p : Law (Trace.Pattern (F × C) V)) (he : Disjoint W O)
    {x x' : Trace.Pattern F V} {y y' : Trace.Pattern C V}
    (hx : ∀ j : ↥V, j.val ∈ I → x j = x' j)
    (hy : ∀ j : ↥V, j.val ∈ W → y j = y' j) :
    (draw p i (I ∪ O) W).mass (y,x) = (draw p i (I ∪ O) W).mass (y',x') := by
  have hv : look (I ∪ O) W (y,x) = look (I ∪ O) W (y',x') := by
    funext j
    by_cases h : j.val ∈ W
    · have ho : j.val ∉ O := fun hj => disjoint_left.mp he h hj
      by_cases hj : j.val ∈ I
      · simp [look,Trace.nearby,h,shown,weave,hj,hx j hj,hy j h]
      simp [look,Trace.nearby,h,shown,weave,hj,ho,hy j h]
    simp [look,Trace.nearby,h]
  exact congrArg (conditional univ p.mass (Trace.nearby W ∘ shown (I ∪ O)) (symbol i)) hv

def revised (p : Law (Trace.Pattern (F × C) V)) (i : Site) (I O W : Finset Site)
    (G : Probe F C V) : Probe F C V :=
  fun z x y => apply (draw p i (I ∪ O) W) (y,z) fun a => G (write i z a) x y

theorem revised_bound (p : Law (Trace.Pattern (F × C) V)) (he : Disjoint W O)
    {G : Probe F C V} (h : Bounded (insert i I) O G) :
    Bounded I O (revised p i I O W G) := by
  constructor
  · intro x y z z' hz
    simp only [revised,apply]
    rw [draw_same (i := i) (y := y) (y' := y) p he hz (fun _ _ => rfl)]
    refine sum_congr rfl fun a _ => congrArg (_ * ·) (h.inner x y _ _ ?_)
    intro j hj
    unfold write
    split
    · rfl
    next hj' => exact hz _ ((mem_insert.mp hj).resolve_left hj')
  · intro z y x x' hx
    exact congrArg (apply _ _) (funext fun a => h.outer (write i z a) y x x' hx)
  intro z x y
  exact apply_bound _ _ fun _ => h.unit ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
