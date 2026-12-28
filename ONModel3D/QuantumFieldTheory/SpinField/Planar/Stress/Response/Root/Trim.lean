module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Cover

/-! The actual local Palm table is an exact trim of the marked finite
net. It contains every report within a hundred cutoff widths and
neither magnetic probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Scaling


variable {N : Nets} {b : Bool} {w : Nets.Sample} {a i : Site}
    {n : ℕ} {h A L : ℝ} {u : Test} {R : Local.Region u}
    {x y : Point 2}

def markedTable (N : Nets) (b : Bool) (w : Nets.Sample) (W : Grid.Window)
    (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (h L c : ℝ) (x y : Point 2) :
    Grid.Table (Grid.Net.Index N.k L ⊕ Fin 2) :=
  Probe.extend (ordinary N b w W ν n h L) z (mesh n) h c x y

theorem Ready.trim (s : Ready R n A h) (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (hℓ : N.length b = n*h)
    (ha : a ∈ R.roots (mesh n)) (hi : i ∈ N.single w a b)
    (f : Contains N.k (Mesh.depth A h) L i)
    (c : ℝ) (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right) :
    let T := markedTable N b w W ν z n h L c x y
    let H := Grid.heights N.k N.D
    let V := localTable ν W H N.k n h (Mesh.depth A h) a (N.cellRecord b a (w,i))
    Mesh.Root.Trim {T with root := .inl f.index} V f.labels (100 * (h * Mesh.depth A h)) := by
  intro T H V
  refine ⟨f.labels_origin.symm, ?_, ?_, ?_, ?_⟩
  · intro j
    exact local_position ν W s.positive hℓ hi j
  · intro j g
    exact funext (local_channel ν W hℓ s.depth hi j none g)
  · intro j d g
    exact funext fun σ => congrArg (Chain.cost h⁻¹ d * ·)
      (local_channel ν W hℓ s.depth hi j (some d) g σ)
  · rintro (j|j) hd
    · exact f.near s.positive s.spacing hℓ s.depth (w := w) j hd
    · exact False.elim ((s.far ha hi hx hy j).not_ge hd)

theorem Covers.contains (f : Covers N b w R n (Mesh.depth A h) L)
    (ha : a ∈ R.roots (mesh n)) (hi : i ∈ N.single w a b) :
    Contains N.k (Mesh.depth A h) L i :=
  f a ha i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
