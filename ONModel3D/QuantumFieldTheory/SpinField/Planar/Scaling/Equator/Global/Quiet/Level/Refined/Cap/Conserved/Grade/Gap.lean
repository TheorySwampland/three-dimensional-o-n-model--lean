module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Silent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Descend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Bound
import Mathlib.Tactic.Linarith

/-! At twist below one, a vector invisible to single magnetic words descends until the bottom layer. A nonzero primary would violate the radial unitarity bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


include hc hb
theorem silent_zero (hΔ : Δ < 1) (hbase : ∀ u ∈ silent G Δ Δ, u = 0) (m : ℕ)
    {s : ℝ} (hs : (m:ℝ) ≤ s) {u : level G Δ (Δ+m)}
    (hu : u ∈ silent G Δ (Δ+m))
    (he : (action hc hb (Δ+m)).C u = Triple.weight s • u) : u = 0 := by
  induction m generalizing s with
  | zero =>
    have h : ∀ u ∈ silent G Δ (Δ+(↑(0:ℕ):ℝ)), u = 0 := by
      rw [Nat.cast_zero,add_zero]
      exact hbase
    exact h _ hu
  | succ m ih =>
    let d := Δ+((m+1:ℕ):ℝ)
    let p := Δ+(m:ℝ)
    have hd : d-1=p := by unfold d p; push_cast; ring
    have hs₁ : 1 ≤ s := by push_cast at hs; linarith
    have h₀ : 0 < s := zero_lt_one.trans_le hs₁
    have hv : descend hc hb d p hd u = 0 := by
      have hC := casimir hc hb d p hd u
      rw [he,map_smul] at hC
      refine Triple.descend (action hc hb p)
        (silent_generator hc hb (by decide : (0:Fin 3) ≠ 1))
        (silent_generator hc hb (by decide : (0:Fin 3) ≠ 2))
        (silent_generator hc hb (by decide : (1:Fin 3) ≠ 2))
        h₀ (silent_lower hc hb hd u hu) hC.symm ?_
      intro t ht v hw hq
      refine ih ?_ hw hq
      push_cast at hs
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl|rfl <;> linarith only [hs]
    let v : Primary G Δ d := ⟨u.val,lowest hc hb d p hd hv⟩
    by_contra hn
    have hn' : v ≠ 0 := by
      intro h
      have hh : v.val = 0 := congrArg Subtype.val h
      exact hn (Subtype.ext hh)
    have hv' : (angles hc hb d).C v = (s*(s+1)) • v := by
      apply Subtype.ext
      have hh : ((action hc hb d).C u).val = (s*(s+1)) • u.val :=
        congrArg Subtype.val he
      exact hh
    have ht := Conserved.bound _ (angular_positive hc hb d) hn' hs₁ hv'
    unfold d at ht
    linarith only [ht,hs,hΔ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
