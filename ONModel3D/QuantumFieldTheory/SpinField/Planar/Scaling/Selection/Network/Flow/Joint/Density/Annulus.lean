module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Margin

/-! The same annular integrals with and without marked shells, tested by all real linear functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open scoped Classical

namespace Annulus

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ) (N : Tuning κ) (Z : Family → J) (I : Family → Point 2 → J)
    (q e m : J)

def Total (E : Set (Point 2)) (f : Point 2 → J) (v : J) : Prop :=
  ∀ μ : Dual ℝ J, IntegrableOn (fun y => μ (f y)) E ∧ μ v = ∫ y in E, μ (f y)

def total (E : Set (Point 2)) (f : Point 2 → J) : J :=
  if h : ∃ v, Total E f v then h.choose else 0

def close (t : Rooted) (n : ℕ) : Set (Point 2) := {y | ((t,n),y) ∈ F.shells N}

def remote (t : Hulled) (n : ℕ) : Set (Point 2) := {y | ((t,n),y) ∈ F.beyond N Prod.snd 0}

def outer (n : ℕ) : Set (Point 2) := {y | ((Frame.unit,n),y) ∈ F.beyond N id 1}

def plain (t : Rooted) : Family := join t.1 (leaf t.2)

def near (t : Rooted) (n : ℕ) : J :=
  e * (total (close F N t n) (I (plain t)) - m * Z (plain t))

def masked (t : Rooted) (n : ℕ) : J :=
  q^n * (total (close F N t n) (I (F.husk N (t,n))) - m * Z (F.husk N (t,n)))

def stem (t : Rooted) (n : ℕ) (i : κ) : J :=
  q^(n+1) * ∑ k, F.ends.right i k • Z (F.stem N k (t,n))

def input (c : Fin 2) (n : ℕ) (i : κ) : J :=
  ∑ k, F.ends.left i k • near F N Z I e m (F.sample N k c) n

def far (t : Hulled) (n : ℕ) : J := total (remote F N t n) (I t.1)

def wrapped (t : Hulled) (n : ℕ) : J := total (remote F N t n) (I (Frame.wrap (t,n)))

def crown (t : Hulled) (n : ℕ) (i : κ) : J :=
  ∑ k, F.ends.left i k • Z (join t.1 (F.crown k (t,n)))

def output (n : ℕ) (i : κ) : J :=
  ∑ k, F.ends.right i k • total (outer F N n) (I (F.lowWord k))

def tail (n : ℕ) (i : κ) : J :=
  ∑ k, F.ends.right i k • total (outer F N n) (I (F.core' k (Frame.unit,n)))

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
