module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror

/-! Finite real linear combinations of inner tests against a fixed
exterior. A vertical insertion shares one sampled site between its
two legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Replica.Free (Dose Legs)

variable {I J : Type}

def act (φ : I → J →₀ ℝ) (w : I →₀ ℝ) : J →₀ ℝ :=
  ∑ i ∈ w.support, w i • φ i

def pure (i : I) : I →₀ ℝ := Finsupp.single i 1

def draw : List (I →₀ ℝ) → List I →₀ ℝ
  | [] => pure []
  | w::l => act (fun i => act (fun p => pure (i::p)) (draw l)) w

abbrev Term := Legs × Legs
abbrev Vector := Term →₀ ℝ

def legs (c : Bool) (P : List Site) : Legs := P.map (Prod.mk c)

def basis (P N : Legs) : Vector := pure (P,N)

def tensor (P N Q R : List Dose) : Vector :=
  act (fun p => act (fun n => act (fun q => act (fun r =>
    basis (legs true p ++ legs false q) (legs true n ++ legs false r))
    (draw R)) (draw Q)) (draw N)) (draw P)

def power (v : Dose) (a b : ℕ) : Vector :=
  tensor (List.replicate a v) [] (List.replicate b v) []

def insert (i : Site) (c : Bool) (u : Term) : Term :=
  ((c,i)::u.1,(!c,i)::u.2)

def insertAt (i : Site) (c : Bool) (V : Vector) :=
  act (fun u => pure (insert i c u)) V

def raise (w : Dose) (V : Vector) : Vector :=
  act (fun i => insertAt i true V + insertAt i false V) w

def held (A : Set Site) (V : Vector) :=
  ∀ u ∈ V.support, Ring.inside A u.1 u.2

def inner (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (U V : Vector) :=
  sum U (fun u => sum V (fun v => Ring.gram ν z n i k u.1 u.2 v.1 v.2))

def test {K : Type} (ν : State) (z : UnitFn) (n : ℕ) (f : K → Dose)
    (s : Finset K) (P N : Legs) (V : Vector) :=
  sum V (fun u => Ring.scaled ν z n f s (u.1 ++ P) (u.2 ++ N))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
