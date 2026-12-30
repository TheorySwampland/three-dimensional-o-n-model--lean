module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Spaced

/-! When a refinement preserves the algebra attached to each
union of old cells, lifting the three strip labels gives the
same corrected one-sided reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement

open Finset
open Refined.Valuation

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {U A B S T : Finset ι} {p : Grid ι} {π : κ → ι} {f : Finset ι → ℝ} {g : Finset κ → ℝ}

open Refined.Parity
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {N : Finset κ → VonNeumannAlgebra H}
    {x Ω : H} {wide : ι → ι → Prop} {far : κ → κ → Prop}

def Agrees (M : Finset ι → VonNeumannAlgebra H) (N : Finset κ → VonNeumannAlgebra H)
    (π : κ → ι) := ∀ S, M S = N (pull π S)

omit [Fintype ι] [DecidableEq κ] in
theorem Agrees.cost (h : Agrees M N π) (x Ω : H) :
    Parity.cost M x Ω = Parity.cost N x Ω ∘ pull π := by
  funext S
  rw [Parity.cost,h S]
  rfl

omit [DecidableEq κ] in
theorem Agrees.outer (h : Agrees M N π) (x : H) :
    outerInfo M x = outerInfo N x ∘ pull π := by
  funext S
  rw [outerInfo,outside,h S,h univ,pull_full]
  rfl

omit [Fintype ι] in
theorem Agrees.observed (h : Agrees M N π) (x : H) (U A B : Finset ι) :
    Valuation.observed M x U A B = Valuation.observed N x (pull π U) (pull π A) (pull π B) := by
  rw [Valuation.observed,Valuation.observed,h U,h A,h (U ∪ B),pull_union]

omit [Fintype ι] in
theorem Agrees.four (h : Agrees M N π) (u : Represents M x Ω f U A B)
    (v : Represents N x Ω g (pull π U) (pull π A) (pull π B)) :
    four f U A B = four (g ∘ pull π) U A B := by
  rw [pull_four,u,v,changeAt,changeAt,h.observed x,h.observed Ω,h.cost,pull_four]

omit [Fintype ι] in
theorem pull_cut (π : κ → ι) (h : ∀ i j, wide (π i) (π j) → far i j)
    (c : Valuation.Cut wide (fun _ => True) U A B) :
    Valuation.Cut far (fun _ => True) (pull π U) (pull π A) (pull π B) :=
  ⟨trivial,pull_disjoint π c.left,pull_disjoint π c.right,fun i hi j hj =>
    h i j (c.apart _ (mem_pull.mp hi) _ (mem_pull.mp hj))⟩

omit [DecidableEq ι] [Fintype ι] in
theorem gap_x (p : Grid ι) (hp : ∀ i j, p.separated i j → wide i j) : p.x.gap wide :=
  fun i j h => hp i j fun hc => h.not_ge hc.1.2

omit [DecidableEq ι] [Fintype ι] in
theorem gap_y (p : Grid ι) (hp : ∀ i j, p.separated i j → wide i j) : p.y.gap wide :=
  fun i j h => hp i j fun hc => h.not_ge hc.2.1.2

omit [DecidableEq ι] [Fintype ι] in
theorem gap_z (p : Grid ι) (hp : ∀ i j, p.separated i j → wide i j) : p.z.gap wide :=
  fun i j h => hp i j fun hc => h.not_ge hc.2.2.2

theorem Agrees.energy (h : Agrees M N π) (u : Tested M x Ω wide f) (v : Tested N x Ω far g)
    (hp : ∀ i j, p.separated i j → wide i j)
    (hd : ∀ i j, wide (π i) (π j) → far i j) :
    p.energy f = (lift p π).energy g ∘ pull π := by
  rw [← pull_energy]
  funext S
  exact p.intrinsic (gap_x p hp) (gap_y p hp) (gap_z p hp) (ok := fun _ => True)
    (fun _ _ => trivial)
    (fun _ _ _ c => h.four (u.reads c).1 (v.reads (pull_cut π hd c)).1) trivial

theorem Agrees.single (h : Agrees M N π) (u : Tested M x Ω wide f) (v : Tested N x Ω far g)
    (hp : ∀ i j, p.separated i j → wide i j)
    (hd : ∀ i j, wide (π i) (π j) → far i j) :
    Parity.single M x Ω p f = Parity.single N x Ω (lift p π) g ∘ pull π := by
  rw [Parity.single,Parity.single,h.cost,h.outer,h.outer,h.energy u v hp hd]
  exact pull_corrected π _ _ (outerInfo N x - outerInfo N Ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement
