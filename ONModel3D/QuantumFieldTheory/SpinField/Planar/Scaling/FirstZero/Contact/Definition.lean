module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! Contacts are counted with multiplicity. The discrepancy compares
magnetic moments before and after changing every test by the same map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

def Apart (f g : RealTest) := Disjoint (tsupport ⇑f) (tsupport ⇑g)

def Within (D : Set (Point 2)) (P : List RealTest) :=
  ∀ f ∈ P, Local.Inside D f

def diff (μ : FieldLaw 2) (T : RealTest →ₗ[ℝ] RealTest) (P N : List RealTest) : ℂ :=
  moment μ P N - moment μ (P.map T) (N.map T)

def Remainder (g : RealTest) (s : ℕ → RealTest) : Prop :=
  (∀ n, Window (s n)) ∧ (∀ n y, s n y ≤ g y) ∧
  Tendsto (fun n => ∫ y, s n y) atTop (𝓝 0)

def Small (D : Set (Point 2)) (L : RealTest → RealTest → ℂ) : Prop :=
  ∀ {g : RealTest}, Local.Inside D g → ∀ {s : ℕ → RealTest}, Remainder g s →
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, ∀ p : RealTest, Local.Inside D p →
      (∫ y, p y) = 1 → ‖L p (s n)‖ < ε

def Row (μ : FieldLaw 2) (f : RealTest) (P : List RealTest) (a : ℝ) : Prop :=
  ∀ g ∈ P, Pencil.price μ f g ≤ a

def Bound (μ : FieldLaw 2) (P N : List RealTest) (a : ℝ) : Prop :=
  ∀ f ∈ P, Row μ f N a

variable {D : Set (Point 2)} {P N : List RealTest} {f : RealTest}

theorem Within.windows (hp : Within D P) : Windows P := fun g hg => (hp g hg).1

theorem Within.cons (hp : Within D P) (hf : Local.Inside D f) : Within D (f :: P) := by
  simpa only [Within,List.forall_mem_cons] using And.intro hf hp

theorem Within.perm (hp : Within D P) (h : P.Perm N) : Within D N :=
  fun g hg => hp g (h.mem_iff.mpr hg)

theorem Within.append (hp : Within D P) (hn : Within D N) : Within D (P ++ N) :=
  fun g hg => (List.mem_append.mp hg).elim (hp g) (hn g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
end
