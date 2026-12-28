module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Exchange

/-! Reconstruct the four full arms by successively exposing the two
small first exits in each bridge and the two larger first exits in
the first bridge. All suffixes retain their own terminal times. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open NonGaussian Bridge Bridge.Chain
open Amplitude (before rest traced tail Unmet Clear clear)
open scoped ENNReal Classical

variable {I E : Type} {D H : I → Prop}

private theorem split_mem (D : I → Prop) (u : List I) (a : I) :
    a ∈ u ↔ a ∈ before D u ∨ a ∈ rest D u := by
  induction u with
  | nil => simp [before,rest]
  | cons i u ih =>
    by_cases hi : D i
    · unfold before rest at *
      simp [hi,ih,or_assoc]
    simp [before,rest,hi]

private theorem clear_iff (h : ∀ i, D i → H i) (u v w z : List I) :
    Clear D H u v w z ↔
      Unmet (rest D u ++ rest D v) (before D w ++ before D z) ∧
      Unmet (rest D w ++ rest D z)
        ((before D u ++ before D v) ++ (before H (rest D u) ++ before H (rest D v))) := by
  rw [Clear,before_nested h u,before_nested h v]
  simp only [Unmet,List.mem_append,or_assoc,or_left_comm]

private theorem middle_iff (H : I → Prop) (u v j : List I) :
    Unmet (u++v) j ↔ Unmet (before H u ++ before H v) j ∧
      Unmet (rest H u ++ rest H v) j := by
  simp only [Unmet,List.mem_append,split_mem H u,split_mem H v]
  grind

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
    {U V : I × I}

private theorem final_tables (a b U V : I × I) (p q : I → ℝ) (i j k : List I) :
    table g a U p (fun u v => table g b V q (fun w z =>
      if (Unmet k j ∧ Unmet (u++v) j) ∧ Unmet (w++z) (i++k) then 1 else 0)) =
      if Unmet k j then tail g a U p j * tail g b V q (i++k) else 0 := by
  by_cases hk : Unmet k j
  · rw [ite_eq_left hk]
    simp only [table,Amplitude.tail,← ENNReal.tsum_mul_right]
    simp only [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => tsum_congr fun v => tsum_congr fun w => tsum_congr fun z => ?_
    by_cases h₁ : Unmet (u++v) j <;> by_cases h₂ : Unmet (w++z) (i++k) <;>
      simp [hk,h₁,h₂,mul_comm]
  simp [table,hk]

private theorem final_exit (a b : I × I) (hU : Out H U)
    (p q : I → ℝ) (i j : List I) (V : I × I) :
    table g a U p (fun u v => table g b V q (fun w z =>
      if Unmet (u++v) j ∧ Unmet (w++z) (i++(before H u ++ before H v)) then 1 else 0)) =
      traced g H a p (fun a' k _ s =>
        if Unmet k j then tail g a' U s j * tail g b V q (i++k) else 0) := by
  let K (k u v : List I) := table g b V q (fun w z =>
    if (Unmet k j ∧ Unmet (u++v) j) ∧ Unmet (w++z) (i++k) then 1 else 0)
  refine Eq.trans ?_ ((peel g a hU p K).trans ?_)
  · congr 1
    funext u v
    simp only [K,middle_iff H u v]
  congr 1
  funext a' k _ s
  exact final_tables g a' b U V s q i j k

/-- Exact reconstruction before applying the time test. Each of the
two pairs has its own complete initial clock. -/
theorem clear_eq (x y : I) (hDH : ∀ i, D i → H i) (hU : Out H U) (hV : Out D V) :
    (∑' u, ∑' v, ∑' w, ∑' z, if Clear D H u v w z then
      pair g 1 x U.1 U.2 1 u v * pair g 1 y V.1 V.2 1 w z else 0) =
      clear g D H (fun _ _ _ => True) x y U V := by
  have hu : Out D U := ⟨fun h => hU.1 (hDH _ h),fun h => hU.2 (hDH _ h)⟩
  let K (i j u v w z : List I) : ℝ≥0∞ :=
    if Unmet (u++v) j ∧ Unmet (w++z) (i++(before H u ++ before H v)) then 1 else 0
  let J (i u v : List I) := table g (y,y) V 1 (fun w z =>
    K i (before D w ++ before D z) u v (rest D w) (rest D z))
  refine Eq.trans ?_ ((peel g (x,x) hu 1 J).trans ?_)
  · simp only [table,J,← ENNReal.tsum_mul_right,pair_move]
    refine tsum_congr fun u => tsum_congr fun v => tsum_congr fun w => tsum_congr fun z => ?_
    simp only [K,← clear_iff hDH]
    split <;> simp [mul_comm]
  unfold clear
  congr 1
  funext a i _ p
  refine (peel_second g (b := U) a (y,y) hV p 1 (K i)).trans ?_
  congr 1
  funext b j _ q
  simpa only [true_and] using final_exit g a b hU p q i j V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
