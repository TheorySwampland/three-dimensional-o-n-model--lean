module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Definition
public import Mathlib.Analysis.InnerProductSpace.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! # A lattice layer and its magnetic generators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


abbrev Letter := Fin 2 × Site

def evaluate (L : List Letter) (σ : SpinConfiguration 2) : ℝ :=
  (L.map fun a => (σ a.2).val a.1).prod

structure HalfWord (t : Fin 3) where
  letters : List Letter
  safe : ∀ a ∈ letters, 0 ≤ a.2 t

namespace HalfWord

variable {t : Fin 3}

def empty (t : Fin 3) : HalfWord t := ⟨[], by simp⟩

def insert (i : Fin 2) (w : HalfWord t) : HalfWord t where
  letters := (i, 0) :: w.letters
  safe := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_rfl
    exact w.safe a h

def shift (v : Site) (hv : 0 ≤ v t) (w : HalfWord t) : HalfWord t where
  letters := w.letters.map fun a => (a.1, v + a.2)
  safe := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact add_nonneg hv (w.safe b hb)

def read (w : HalfWord t) := evaluate w.letters

end HalfWord

def kernel (ν : Grid.Law) {t : Fin 3} (w z : HalfWord t) : ℂ :=
  (∫ σ, w.read (σ ∘ axisReflection t 0) * z.read σ ∂ν.toMeasure : ℝ)

structure Layer (ν : Grid.Law) (t : Fin 3) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  T : H →L[ℂ] H
  U : Site → (H →L[ℂ] H)
  M : Fin 2 → (H →L[ℂ] H)
  V : HalfWord t → H
  dense : Dense (Submodule.span ℂ (Set.range V) : Set H)
  pair : ∀ w z, ⟪V w, V z⟫_ℂ = kernel ν w z
  T_positive : T.IsPositive
  T_norm : ‖T‖ ≤ 1
  U_zero : U 0 = 1
  U_add : ∀ v w, U (v + w) = U v * U w
  U_star : ∀ v, star (U v) = U (-v)
  U_update : ∀ v, U (Function.update v t 0) = U v
  commute : ∀ v, Commute T (U v)
  M_star : ∀ i, star (M i) = M i
  M_norm : ∀ i, ‖M i‖ ≤ 1
  shift : ∀ v (hv : 0 ≤ v t) w, (T ^ (v t).toNat * U v) (V w) = V (w.shift v hv)
  insert : ∀ i w, M i (V w) = V (w.insert i)

namespace Layer

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (L : Layer ν t H)

def vac : H := L.V (HalfWord.empty t)

def step (v : Site) : H →L[ℂ] H := L.T ^ (v t).toNat * L.U v

def word (L : Layer ν t H) : List Letter → (H →L[ℂ] H)
  | [] => 1
  | [(i,_)] => L.M i
  | (i,u) :: (j,v) :: zs => L.M i * (L.step (v-u) * word L ((j,v) :: zs))

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
