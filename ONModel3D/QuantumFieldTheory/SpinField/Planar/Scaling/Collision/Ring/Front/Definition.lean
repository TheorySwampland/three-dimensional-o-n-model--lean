module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! Charge-dependent separation of the exterior legs from an ordered
plan. Remote negative legs retain the radius of the remote point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian Replica
open Free (Dose Legs)
open Harmonic.Spatial (point)

variable {K : Type}

structure Front (n : ℕ) (r : K → ℝ) (D : K → Zone) (b : Site → ℝ) (P N : Legs) : Prop where
  left : ∀ i ∈ P, ∀ j, ∀ x ∈ (D j).region, r j / 4 ≤ dist (point n i.2) x
  right : ∀ i ∈ N, ∀ j, ∀ x ∈ (D j).region, b i.2 / 4 ≤ dist (point n i.2) x
  plain : ∀ i ∈ P, ∀ l ∈ N, i.1 = l.1 → b l.2 / 4 ≤ dist (point n i.2) (point n l.2)

def scaled (ν : State) (z : UnitFn) (n : ℕ) (f : K → Dose) (s : Finset K) (P N : Legs) :=
  spinUnit z n ^ (P.length + N.length) * Layer.read ν f s P N

def marked (ν : State) (z : UnitFn) (n : ℕ) (f : K → Dose) (s : Finset K)
    (P N : Legs) (i : Site) :=
  ∑ l : Bool, scaled ν z n f s ((l,i)::P) ((!l,i)::N)

def mass (Δ : ℝ) (b : Site → ℝ) (P N : Legs) : ℝ :=
  32 ^ (P.length + N.length) * (N.map fun l => factor Δ (b l.2)).prod

def budget (z : UnitFn) (Δ : ℝ) (n : ℕ) (b : Site → ℝ) (i : Site) :=
  rightUnit z Δ n (b i)

def Range (R : Finset ℝ) (b : Site → ℝ) := ∀ i, b i ∈ R

structure Screen (n : ℕ) (r : K → ℝ) (D : K → Zone) (b : Site → ℝ) (P N : Legs)
    (A : Set Site) (L : ℝ) (Δ : ℝ) : Prop extends Front n r D b P N where
  one : 1 ≤ L
  bound : ∀ i ∈ A, factor Δ (b i) ≤ L
  out : ∀ i ∈ A, ∀ j, ∀ x ∈ (D j).region, r j / 4 ≤ dist (point n i) x
  back : ∀ i ∈ A, ∀ j, ∀ x ∈ (D j).region, b i / 4 ≤ dist (point n i) x
  source : ∀ x ∈ P, ∀ i ∈ A, b i / 4 ≤ dist (point n x.2) (point n i)
  target : ∀ y ∈ N, ∀ i ∈ A, b y.2 / 4 ≤ dist (point n i) (point n y.2)

def massAt (Γ : Gauge) (b : Site → ℝ) (P N : Legs) : ℝ :=
  32 ^ (P.length + N.length) * (N.map fun l => Γ.rate (b l.2)).prod

def budgetAt (z : UnitFn) (Γ : Gauge) (n : ℕ) (b : Site → ℝ) (i : Site) :=
  rightUnitAt z Γ n (b i)

structure ScreenAt (n : ℕ) (r : K → ℝ) (D : K → Zone) (b : Site → ℝ) (P N : Legs)
    (A : Set Site) (L : ℝ) (Γ : Gauge) : Prop extends Front n r D b P N where
  one : 1 ≤ L
  bound : ∀ i ∈ A, Γ.rate (b i) ≤ L
  out : ∀ i ∈ A, ∀ j, ∀ x ∈ (D j).region, r j / 4 ≤ dist (point n i) x
  back : ∀ i ∈ A, ∀ j, ∀ x ∈ (D j).region, b i / 4 ≤ dist (point n i) x
  source : ∀ x ∈ P, ∀ i ∈ A, b i / 4 ≤ dist (point n x.2) (point n i)
  target : ∀ y ∈ N, ∀ i ∈ A, b y.2 / 4 ≤ dist (point n i) (point n y.2)

theorem Screen.general {n : ℕ} {r : K → ℝ} {D : K → Zone} {b : Site → ℝ}
    {P N : Legs} {A : Set Site} {L Δ : ℝ} (h : Screen n r D b P N A L Δ) :
    ScreenAt n r D b P N A L (homogeneous Δ) :=
  ⟨h.toFront,h.one,h.bound,h.out,h.back,h.source,h.target⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
