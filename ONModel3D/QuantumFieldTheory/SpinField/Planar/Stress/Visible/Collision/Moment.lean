module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Stationary

/-!
# Normal moments of an annular profile

Test the first divergence with the second normal derivative index
and conversely. The Hessian terms agree without any bound on the
profile as the width tends to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Multiple.Expansion.Window.Table (ringRegion)
open scoped Topology ContDiff

abbrev Diagram := Fin 3 → Fin 3 → Fin 3 → Fin 3 → Point 2 → ℝ

def exchange (P : Diagram) : Diagram := fun i j k l => P k l i j

def entry (P : Diagram) (g : RealTest) (a j k l : Fin 3) (x : Point 2) : ℝ :=
  ∑ i, P i j k l x * (x a * wardPartial ℝ i g x)

def moment (P : Diagram) (g : RealTest) : Coefficient := fun a j k l =>
  ∫ x, entry P g a j k l x

def divergence (P : Diagram) (g : RealTest) (a b j l : Fin 3) (x : Point 2) : ℝ :=
  ∑ k, ∑ i, P i j k l x * wardPartial ℝ i (quadratic g a b k) x

def second (P : Diagram) (g : RealTest) (a b j l : Fin 3) (x : Point 2) : ℝ :=
  ∑ k, ∑ i, P i j k l x * (x a * x b * wardPartial ℝ i (wardPartial ℝ k g) x)

theorem second_exchange (P : Diagram) (g : RealTest) (a b j l : Fin 3) (x : Point 2) :
    second (exchange P) g a b l j x = second P g a b j l x := by
  unfold second exchange
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
    rw [partial_comm g k i]

theorem divergence_eq (P : Diagram) (g : RealTest) (a b j l : Fin 3) (x : Point 2) :
    divergence P g a b j l x =
      entry (exchange P) g b l a j x + entry (exchange P) g a l b j x +
        second P g a b j l x := by
  simp only [divergence, partial_quadratic, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, entry,
    exchange, second]

theorem cancel (P : Diagram) (g : RealTest) (a b j l : Fin 3) (x : Point 2) :
    divergence (exchange P) g a b l j x - divergence P g a b j l x =
      entry P g a j b l x + entry P g b j a l x -
      (entry (exchange P) g a l b j x + entry (exchange P) g b l a j x) := by
  rw [divergence_eq, divergence_eq P, second_exchange, show exchange (exchange P) = P from rfl]
  ring

def Testable (P : Diagram) : Prop :=
  ∀ (i j k l : Fin 3) (α : Point 2 → ℝ), Continuous α → tsupport α ⊆ ringRegion →
    Integrable (fun x => P i j k l x * α x)

variable {P : Diagram} {g : RealTest}

theorem Testable.exchange (h : Testable P) : Testable (Collision.exchange P) :=
  fun i j k l => h k l i j

theorem Testable.linear (h : Testable P)
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion) (a i j k l : Fin 3) :
    Integrable (fun x => P i j k l x * (x a * wardPartial ℝ i g x)) :=
  h i j k l _ ((continuous_apply a).mul (wardPartial ℝ i g).continuous)
    ((tsupport_mul_subset_right (f := fun x : Point 2 => x a)
      (g := ⇑(wardPartial ℝ i g))).trans (hcut i))

theorem Testable.first (h : Testable P)
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion) (a j k l : Fin 3) :
    Integrable (entry P g a j k l) :=
  integrable_finsetSum _ fun i _ => h.linear hcut a i j k l

theorem Testable.derivative (h : Testable P) (f : RealTest) (hs : tsupport ⇑f ⊆ ringRegion)
    (j k l : Fin 3) :
    Integrable (fun x => ∑ i, P i j k l x * wardPartial ℝ i f x) :=
  integrable_finsetSum _ fun i _ => h i j k l _ (wardPartial ℝ i f).continuous
    ((Multiple.Expansion.Window.partial_support f i).trans hs)

def testSum (P : Diagram) (g : RealTest) (a b j l : Fin 3) : ℝ :=
  ∑ k, ∫ x, ∑ i, P i j k l x * wardPartial ℝ i (quadratic g a b k) x

theorem integral_divergence (h : Testable P)
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion) (a b j l : Fin 3) :
    Integrable (divergence P g a b j l) ∧
      (∫ x, divergence P g a b j l x) = testSum P g a b j l := by
  have hd (k : Fin 3) := h.derivative _ (quadratic_support hcut a b k) j k l
  exact ⟨integrable_finsetSum _ (fun k _ => hd k), integral_finsetSum _ (fun k _ => hd k)⟩

theorem moment_eq (h : Testable P)
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion) (a b j l : Fin 3) :
    testSum (exchange P) g a b l j - testSum P g a b j l =
      moment P g a j b l + moment P g b j a l -
        (moment (exchange P) g a l b j + moment (exchange P) g b l a j) := by
  obtain ⟨h₁,e₁⟩ := integral_divergence h.exchange hcut a b l j
  obtain ⟨h₂,e₂⟩ := integral_divergence h hcut a b j l
  rw [← e₁, ← e₂, ← integral_sub h₁ h₂]
  simp_rw [cancel]
  have ha := h.first hcut a j b l
  have hb := h.first hcut b j a l
  have hc := h.exchange.first hcut a l b j
  have hd := h.exchange.first hcut b l a j
  exact (integral_sub (ha.add hb) (hc.add hd)).trans
    (congrArg₂ (· - ·) (integral_add' ha hb) (integral_add' hc hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision
end
