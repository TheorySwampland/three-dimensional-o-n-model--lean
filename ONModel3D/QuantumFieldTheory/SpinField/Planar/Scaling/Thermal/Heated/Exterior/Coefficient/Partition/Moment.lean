module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Partition.Definition

/-!
# Common limits of labelled subwords

The same finite ordinal enumerates each chosen subset along both
meshes. An empty magnetic list gives the vacuum moments on that subset.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose.Forest (thermal)
open scoped Topology

open Dose.Cumulant Dose.Forest
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

namespace Partition

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
    {k n : ℕ} {Y : Config 2 n} {j : Fin n → Fin 3}
    {X : Config 2 (k+k)} {M : ℕ}

def Shared (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (v : ℕ → ℕ) (hv : ∀ i, 0 < v i)
    (Y : Config 2 n) (j : Fin n → Fin 3)
    (A : ∀ R : ℕ, 0 < R → (Fin n → LatticeBond) → ℝ) : Prop :=
  ∃ c : ℝ, (∀ x, marks u hu x Y j →
    Tendsto (fun i => A (u i) (hu i) (x i)) atTop (𝓝 c)) ∧
      (∀ x, marks v hv x Y j →
        Tendsto (fun i => A (v i) (hv i) (x i)) atTop (𝓝 c))

namespace Shared

variable {A B : ∀ R : ℕ, 0 < R → (Fin n → LatticeBond) → ℝ} {I : Type}

theorem const (c : ℝ) : Shared u hu v hv Y j (fun _ _ _ => c) :=
  ⟨c,fun _ _ => tendsto_const_nhds,fun _ _ => tendsto_const_nhds⟩

theorem mul (ha : Shared u hu v hv Y j A) (hb : Shared u hu v hv Y j B) :
    Shared u hu v hv Y j (fun R hr x => A R hr x * B R hr x) := by
  obtain ⟨a,ha,ha'⟩ := ha
  obtain ⟨b,hb,hb'⟩ := hb
  exact ⟨a*b,fun x hx => (ha x hx).mul (hb x hx),fun x hx => (ha' x hx).mul (hb' x hx)⟩

theorem neg (ha : Shared u hu v hv Y j A) :
    Shared u hu v hv Y j (fun R hr x => -A R hr x) := by
  obtain ⟨a,ha,ha'⟩ := ha
  exact ⟨-a,fun x hx => (ha x hx).neg,fun x hx => (ha' x hx).neg⟩

variable {f : I → ∀ R : ℕ, 0 < R → (Fin n → LatticeBond) → ℝ}

theorem sum (s : Finset I) (h : ∀ i, Shared u hu v hv Y j (f i)) :
    Shared u hu v hv Y j (fun R hr x => ∑ i ∈ s, f i R hr x) := by
  choose c hc hc' using h
  exact ⟨∑ i ∈ s, c i,fun x hx => tendsto_finsetSum s fun i _ => hc i x hx,
    fun x hx => tendsto_finsetSum s fun i _ => hc' i x hx⟩

theorem prod (s : Finset I) (h : ∀ i, Shared u hu v hv Y j (f i)) :
    Shared u hu v hv Y j (fun R hr x => ∏ i ∈ s, f i R hr x) := by
  choose c hc hc' using h
  exact ⟨∏ i ∈ s, c i,fun x hx => tendsto_finsetProd s fun i _ => hc i x hx,
    fun x hx => tendsto_finsetProd s fun i _ => hc' i x hx⟩

end Shared

def reading (ν : State) (S : LatticeFamily) (p : RealTest) (M : ℕ)
    (X : Config 2 (k+k)) (s : Finset (Fin n)) (R : ℕ) (hr : 0 < R)
    (x : Fin n → LatticeBond) :=
  ∫ σ, (∏ i ∈ s, thermal ν (Unit.T ν) (M+1) R (x i) σ) * insertion ν S p R hr X σ ∂ν.toMeasure

private theorem restrict_marks {x : ℕ → Fin n → LatticeBond} (h : marks u hu x Y j)
    {m : ℕ} (e : Fin m → Fin n) :
    marks u hu (fun i => x i ∘ e) (Y ∘ e) (j ∘ e) := by
  refine ⟨fun i l => h.1 i (e l),?_⟩
  exact tendsto_pi_nhds.mpr fun l => tendsto_pi_nhds.mp h.2 (e l)

theorem subword (h : Separated ν S p u hu v hv) (M : ℕ)
    (hi : Function.Injective X) (hx : ∀ i, ‖X i‖ < 1)
    (hY : Function.Injective Y) (hd : ∀ i l, Y i ≠ X l)
    (hy : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1) (j : Fin n → Fin 3) (s : Finset (Fin n)) :
    Shared u hu v hv Y j (reading ν S p M X s) := by
  let e := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  obtain ⟨c,hc,hc'⟩ := h M k X hi hx s.card (Y ∘ e) (hY.comp e.injective)
    (fun i => hd (e i)) (fun i => hy (e i)) (j ∘ e)
  have he : Finset.univ.map e = s := by
    rw [show e = _ from rfl,← Finset.map_map,Finset.map_univ_equiv]
    exact map_block s
  have hm (R : ℕ) (hr : 0 < R) (x : Fin n → LatticeBond) :
      reading ν S p M X s R hr x = mixed ν S p M R hr X (x ∘ e) := by
    unfold reading mixed
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [← he,Finset.prod_map,Function.comp_apply]
  refine ⟨c,fun x h' => ?_,fun x h' => ?_⟩
  · simpa only [hm] using hc _ (restrict_marks h' e)
  · simpa only [hm] using hc' _ (restrict_marks h' e)

theorem vacuum_moment (h : Separated ν S p u hu v hv) (M : ℕ)
    (hY : Function.Injective Y) (hy : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1)
    (j : Fin n → Fin 3) (s : Finset (Fin n)) :
    Shared u hu v hv Y j (fun R _ x =>
      mean ν (fun σ => ∏ i ∈ s, thermal ν (Unit.T ν) (M+1) R (x i) σ)) := by
  let X : Config 2 (0+0) := fun i => Fin.elim0 i
  have he : ∀ R (hr : 0 < R) σ, insertion ν S p R hr X σ = 1 := by
    intro R hr σ
    simp [insertion,gridWord,signal,StatisticalMechanics.PhaseDiagram.XY.re]
  have hm := subword h M (X := X) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) hY (fun _ l => Fin.elim0 l) hy j s
  convert hm using 1
  funext R hr x
  simp only [reading,he,mul_one,mean]

end Partition
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient
end
