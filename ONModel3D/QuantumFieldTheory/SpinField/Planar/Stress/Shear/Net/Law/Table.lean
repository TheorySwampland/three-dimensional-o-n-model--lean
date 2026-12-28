module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! A finite Gaussian observation table on the magnetic field. The
layout keeps all positional conventions of the lattice chain, while
every report and velocity is a test on the same continuum field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

structure Table (I : Type) where
  root : I
  pos : I → Point 2
  signal : I × Fin 2 → SpinTest 2
  velocity : I → Axis → Fin 2 → SpinTest 2

namespace Table

variable {I : Type} (T : Table I)

def S (u : I × Fin 2) (ω : Field 2) : ℝ := ω (T.signal u)

def V (i : I) (b : Axis) (j : Fin 2) (ω : Field 2) : ℝ := ω (T.velocity i b j)

def layout : Grid.Table I := ⟨T.root,T.pos,0,0⟩

def Supported (x : Point 2) (r : ℝ) : Prop := ∀ u, Inside x r (T.signal u)

structure Valid (μ : FieldLaw 2) (c B : ℝ) : Prop where
  rate : 0 < c
  bound : 1 ≤ B
  signal : ∀ u, Controlled μ c B (T.S u)
  velocity : ∀ i b j, Controlled μ c B (T.V i b j)

variable [Fintype I] (μ : FieldLaw 2)

def chain (y : I × Fin 2 → ℝ) : Chain.Table I :=
  Chain.Table.ofPosterior T.pos μ T.S T.V y

def report (ω : Field 2) (ξ : I × Fin 2 → ℝ) : I × Fin 2 → ℝ :=
  fun u => T.S u ω + ξ u

def read (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (ω : Field 2) : ℝ :=
  meanMixed μ T.S T.V n i b (fun u => T.S u ω)

open scoped Classical in
def layer (M : ℝ) (w : Weight I) (n : ℕ) (ω : Field 2) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i : Fin n → I,
    if Grid.Included T.layout M n i then
      ∑ b : Fin n → Axis, w n i b * T.read μ n i b ω
    else 0

def rootRead (M : ℝ) (w : Weight I) (ω : Field 2) : ℝ :=
  T.layer μ M w 2 ω + T.layer μ M w 3 ω

variable {T μ} {c B : ℝ} {x : Point 2} {r : ℝ}

theorem Valid.memLp (h : T.Valid μ c B) (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    MemLp (T.read μ n i b) 2 μ.toMeasure :=
  memLp_meanMixed h.rate h.bound h.signal h.velocity n i b

theorem Valid.local_read (h : T.Valid μ c B) (hm : RegularLaw μ) (hs : T.Supported x r)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    let Y := (h.memLp n i b).toLp _
    Y ∈ localSpace μ x r ∧ ‖Y‖ ≤ cost c B * Grid.dimension I ^ 4 :=
  meanMixed_local hm hs h.rate h.bound h.signal h.velocity n i b

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
