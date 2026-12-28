module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Analytic

/-!
# Ordered complex-angle measurements on the lattice layer

Each ordered pair of coordinate axes has a fixed spectral representation.
The same representation is used for all words, all heights and both
reflections of a subword.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

abbrev Position := Fin 3 → ℂ

def embed (x : Point 2) : Position := fun i => (x i : ℂ)

structure Frame (ν : Law) (R A : ℝ) (t j : Fin 3) where
  third : Fin 3
  axis : t ≠ j
  first : t ≠ third
  second : j ≠ third
  H : Type
  [groupH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  [completeH : CompleteSpace H]
  K : Type
  [topologyK : TopologicalSpace K]
  [compactK : CompactSpace K]
  L : Spectrum.Layer ν t H
  D : Cone.Modes K 3 R
  π : Cone.Rep K H
  cut : Spectrum.Cut L j third D π
  magnetic : Cone.Magnetic ν A (D.heat π) L.M

attribute [instance] Frame.groupH Frame.innerH Frame.completeH Frame.topologyK Frame.compactK

namespace Frame

variable (P : Frame ν R A t j) {ι : Type*}

def insert (i : Fin 2) := (magneticUnit ν R : ℂ) • P.L.M i

def link (z : ℂ) (u v : Position) :=
  P.D.transfer P.π z (v t - u t) (v j - u j) (v P.third - u P.third)

def operator (l : ι → Fin 2) (x : ι → Position) (z : ℂ) (p : List ι) :=
  chain (P.insert ∘ l) (fun a b => P.link z (x a) (x b)) p

def sample (l : ι → Fin 2) (x : ι → Position) (z : ℂ) (p : List ι) :=
  ⟪P.L.vac, P.operator l x z p P.L.vac⟫_ℂ

def product (b : ℝ) (p : List Letter) :=
  P.operator Prod.fst (embed ∘ Prod.snd) (b * Complex.I) p

def reading (b : ℝ) (p : List Letter) :=
  ⟪P.L.vac, P.product b p P.L.vac⟫_ℂ

theorem insert_self (i : Fin 2) : star (P.insert i) = P.insert i := by
  rw [insert, star_smul, P.L.M_star]
  simp

theorem analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (l : ι → Fin 2) {x : E → ι → Position} {z : E → ℂ}
    (hx : ∀ i k, Differentiable ℂ (fun w => x w i k))
    (hz : Differentiable ℂ z) (p : List ι) :
    Differentiable ℂ (fun w => P.sample l (x w) (z w) p) := by
  have hd : Differentiable ℂ (fun w => P.operator l (x w) (z w) p) := by
    refine chain_holo (P.insert ∘ l) (fun w i k => P.link (z w) (x w i) (x w k)) ?_ p
    intro i k a
    exact P.D.differentiableAt_transfer P.π (hz a)
      ((hx k t).sub (hx i t) a) ((hx k j).sub (hx i j) a)
      ((hx k P.third).sub (hx i P.third) a)
  exact (innerSL ℂ P.L.vac).differentiable.comp
    (hd.clm_apply (differentiable_const P.L.vac))

theorem sample_map {κ : Type*} (l : ι → Fin 2) (x : ι → Position) (z : ℂ)
    (p : List κ) (f : κ → ι) :
    P.sample l x z (p.map f) = P.sample (l ∘ f) (x ∘ f) z p := by
  rw [sample, operator, chain_map]
  rfl

theorem reading_list (b : ℝ) (l : Fin n → Fin 2) (x : Config 2 n)
    (e : Equiv.Perm (Fin n)) :
    P.reading b (arrange l x e) =
      P.sample l (embed ∘ x) (b * Complex.I) (List.ofFn e) := by
  have he : arrange l x e = (List.ofFn e).map fun i => (l i, x i) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  exact P.sample_map Prod.fst (embed ∘ Prod.snd) (b * Complex.I) (List.ofFn e)
    (fun i => (l i, x i))

end Frame

abbrev Frames (ν : Law) (R A : ℝ) := ∀ t j : Fin 3, t ≠ j → Frame ν R A t j

def signal (P : Frames ν R A) : Signal := fun _ t j l x b =>
  if h : t ≠ j then (P t j h).reading b (ordered t l x) else 0

theorem signal_eq (P : Frames ν R A) (h : t ≠ j) (l : Fin n → Fin 2)
    (x : Config 2 n) (b : ℝ) :
    signal P n t j l x b = (P t j h).reading b (ordered t l x) := dite_eq_left h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
