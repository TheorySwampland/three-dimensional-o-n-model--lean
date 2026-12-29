module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A common limit for the real-component expansion. Each true spin
and centered oriented bond is placed at the origin first. The locations
enter through translation alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
    {m n : ℕ} {X : Config 2 m} {Y : Config 2 n}

def slot (ν : Bond.State) (S : LatticeFamily) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (d : Fin n → Fin 3) (l : Fin m → Fin 2) :
    Fin n ⊕ Fin m → ℕ → Observable :=
  Sum.elim (fun j i => source ν (u i) (d j)) (fun j i => spin ν S p (u i) (hu i) (l j))

theorem local_source (ν : Bond.State) (R r : ℕ) (d : Fin 3) : Local r (source ν R d) := by
  have hz : (0 : Site) ∈ box (max 1 r) := mem_box_norm.mpr (by rw [norm_zero]; positivity)
  have hd : target (0,d) ∈ box (max 1 r) :=
    Critical.Cut.box_subset (le_max_left 1 r)
      (Pressure.step_mem_box_succ
        (show (0:Site) ∈ box 0 by rw [mem_box_norm,norm_zero,Nat.cast_zero]) d).1
  refine ⟨.of_continuous (continuous_const.mul
    (continuous_const.sub (bondValue 2 (0,d)).continuous)),fun σ τ he => ?_⟩
  simp only [source,bondValue_apply,he 0 hz,he _ hd]

theorem local_spin (ν : Bond.State) (S : LatticeFamily) (p : RealTest) (R r : ℕ)
    (hr : 0 < R) (c : Fin 2) : Local r (spin ν S p R hr c) := by
  refine ⟨(coordinate_bounded 0 c).smul _,fun σ τ he => ?_⟩
  simp only [spin,he 0 (show (0:Site) ∈ box (max 1 r) by rw [mem_box_norm,norm_zero]; positivity)]

theorem local_slot (ν : Bond.State) (S : LatticeFamily) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (d : Fin n → Fin 3) (l : Fin m → Fin 2)
    (a : ℝ) (_ha : 0 < a) (j : Fin n ⊕ Fin m) :
    ∀ᶠ i in atTop, Local ⌊a * (u i : ℝ)⌋₊ (slot ν S p u hu d l j i) := by
  cases j with
  | inl j => exact .of_forall fun _ => local_source ..
  | inr j => exact .of_forall fun _ => local_spin ..

def centersAt (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (X : Config 2 m) (x : ℕ → Fin n → LatticeBond) (i : ℕ) : Fin n ⊕ Fin m → Site :=
  Sum.elim (fun j => (x i j).1) (Collision.cell (reciprocal (u i) (hu i)) ∘ X)

theorem marks.center (hs : StrictMono u) (X : Config 2 m)
    {d : Fin n → Fin 3} {x : ℕ → Fin n → LatticeBond} (hx : marks u hu x Y d) :
    Centers u hu (centersAt u hu X x) (Sum.elim Y X) := by
  refine tendsto_pi_nhds.mpr ?_
  rintro (j | j)
  · exact tendsto_pi_nhds.mp hx.2 j
  exact tendsto_pi_nhds.mp (rounded_centers hs hu X) j

theorem component_products (hν : IsFreeBoundaryState betaChi ν) (hs : StrictMono u) (ht : StrictMono v)
    (hj : Joint ν hS p u hu v hv) (ht' : Prepared ν hS p u hu v hv)
    (hp : Spins ν hS p u hu v hv) (hi : Function.Injective X) (hy : Function.Injective Y)
    (hc : ∀ i j, Y i ≠ X j) (d : Fin n → Fin 3) (l : Fin m → Fin 2) :
    share u hu v hv (Sum.elim Y X)
      (fun z => scoreAt ν z (slot ν S p u hu d l))
      (fun z => scoreAt ν z (slot ν S p v hv d l)) := by
  have he : Function.Injective (Sum.elim Y X) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (hy h)
    · exact (hc i j h).elim
    · exact (hc j i h.symm).elim
    · exact congrArg Sum.inr (hi h)
  refine commonProduct hν hs ht hj he (local_slot ν S p u hu d l) (local_slot ν S p v hv d l) ?_
  rintro a ha ε hε (j|j)
  · obtain ⟨F,_,hu',hv'⟩ := ht'.approx hs.tendsto_atTop ht.tendsto_atTop ha hε (d j)
    exact ⟨F,hu',hv'⟩
  exact hp a ha ε hε (l j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
