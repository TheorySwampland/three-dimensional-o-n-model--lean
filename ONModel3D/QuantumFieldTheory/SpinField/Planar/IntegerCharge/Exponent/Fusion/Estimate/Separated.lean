module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Moving

/-! Off the diagonal every leg may move inside its assigned window.
The window is fixed before refining the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Quad (d)
open Gram (physical g f b)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

variable {x y u v : Point 2} {P Q T U : Pair} {H C s t R : ℝ}
  {ι : Type*} {l : Filter ι} {k : ι → ℕ} {X Y : ι → Pair}

theorem moving_b (h : Quad.Data ν S z μ Δ α) (hk : Tendsto k l atTop)
    (hi : Gram.Distinct P Q T U) (hx : Tendsto X l (𝓝 T)) (hy : Tendsto Y l (𝓝 U)) :
    Tendsto (fun i => b (Gram.read ν z (k i)) P Q (X i) (Y i)) l
      (𝓝 (b (physical ν z) P Q T U)) := by
  classical
  let Z (i : ι) (x : Point 2) :=
    if x = T.1 then (X i).1 else if x = T.2 then (X i).2 else
    if x = U.1 then (Y i).1 else if x = U.2 then (Y i).2 else x
  have hz (x : Point 2) : Tendsto (fun i => Z i x) l (𝓝 x) := by
    unfold Z
    by_cases h₁ : x = T.1
    · simp only [h₁, ite_true]
      exact hx.fst_nhds
    simp only [ite_eq_right h₁]
    by_cases h₂ : x = T.2
    · simp only [h₂, ite_true]
      exact hx.snd_nhds
    simp only [ite_eq_right h₂]
    by_cases h₃ : x = U.1
    · simp only [h₃, ite_true]
      exact hy.fst_nhds
    simp only [ite_eq_right h₃]
    by_cases h₄ : x = U.2
    · simp only [h₄, ite_true]
      exact hy.snd_nhds
    simp only [ite_eq_right h₄]
    exact tendsto_const_nhds
  have ht := moving h hk (p := [P.1,P.2,Q.1,Q.2]) (n := [T.1,T.2,U.1,U.2])
    (X := Z) hi (fun x _ => hz x)
  refine ht.congr fun i => ?_
  simp [Gram.Distinct] at hi
  simp only [b,List.map_cons,List.map_nil]
  congr 2 <;> simp only [Z] <;> grind only

theorem moving_entry (h : Quad.Data ν S z μ Δ α) (hk : Tendsto k l atTop)
    (hi : Gram.Distinct P Q T U) (hx : Tendsto X l (𝓝 T)) (hy : Tendsto Y l (𝓝 U)) :
    Tendsto (fun i => Gram.entry (Gram.read ν z (k i)) P Q (X i) (Y i)) l
      (𝓝 (Gram.entry (physical ν z) P Q T U)) := by
  have ht : [T.1,T.2,U.1,U.2].Nodup := by simp [Gram.Distinct] at hi ⊢; grind only
  refine Tendsto.mul ?_ (moving_b h hk hi hx hy)
  have hq := moving_f h hk ht hx hy
  have hf : Quad.F ν z T.1 T.2 U.1 U.2 = f (physical ν z) T U := by
    simp [Quad.F, f, physical, show ¬(T.1 = T.2 ∨ U.1 = U.2) by simp at ht; grind]
  rwa [hf] at hq

theorem off_diagonal (h : Quad.Data ν S z μ Δ α) {B : Set (Pair × Pair)} (hB : IsCompact B)
    (hi : ∀ x ∈ B, Gram.Distinct P Q x.1 x.2)
    {D : Set ℝ} (ho : IsOpen D)
    (he : ∀ x ∈ B, Gram.entry (physical ν z) P Q x.1 x.2 ∈ D) :
    ∀ᶠ k in atTop, ∀ x ∈ B, Gram.entry (Gram.read ν z k) P Q x.1 x.2 ∈ D := by
  refine on_compact (p := fun k T U => Gram.entry (Gram.read ν z k) P Q T U ∈ D) hB fun x hx => ?_
  have ha : Tendsto Prod.fst (𝓝 x ×ˢ (atTop : Filter ℕ)) (𝓝 x) := tendsto_fst
  exact (moving_entry h tendsto_snd (hi x hx) ha.fst_nhds ha.snd_nhds).eventually
    (ho.mem_nhds (he x hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
end
