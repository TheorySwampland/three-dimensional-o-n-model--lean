module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Expand

/-! The exact group residual is a joint observation in relative
coordinates. Apply the free comparison at the enclosing wall, keeping
the root of each component in its own channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open Induction (Diameter)
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics (shift)

variable {I : Type} [Fintype I] [DecidableEq I] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {M R m k l n : ℕ} {a W c H U B η D : ℝ}
  {x : I → LatticeBond} {r : I → ℝ} {g : I → I} {s A : Finset I}
  {q : I → Prop} [DecidablePred q] {flag : Bool} {j : Fin 2} {z : I}

theorem piece_joint :
    piece ν T M R m x q flag j z g s =
      joint (fun A : Cell g s => center x z A) (fun A =>
        body ν T M R m x q flag j A.val (pivot A)) := by
  funext σ
  rw [piece,joint,← prod_coe_sort (leftover g s)]
  refine prod_congr rfl fun A _ => ?_
  change cluster ν T M R m x q flag j A.val (shift (-(x z).1) σ) =
    cluster ν T M R m x q flag j A.val
      (shift (-(x (pivot A)).1) (shift (center x z A) σ))
  apply congrArg
  funext i
  simp [shift,center,← add_assoc]

theorem located (h : Band k B η D n) (hz : z ∈ A) :
    DependsOn (body ν T M R m x q flag j A z) (box (max 1 (radius B η x r A)) : Set Site) := by
  refine body_depends fun i hi => ?_
  by_cases he : k ≤ radius B η x r A
  · have h' := le_mul_of_one_le_left (gap_pos (x i) (x z)).le
      (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k from h.step))
    exact h'.trans ((shell_large h.step h.far he hi hz).trans (Nat.cast_le.mpr (le_max_right ..)))
  have he' : i = z := mem_singleton.mp (shell_single h.step h.far (lt_of_not_ge he) hz ▸ hi)
  rw [he']
  simp [gap]

theorem piece_bound [Nonempty I] (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (ha : 0 ≤ a) (hc : 0 < c) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hcost : ∀ l ≥ k, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hw : Control ν a W) (h : Band k B η D n)
    (hl : Sharp ν T M R m k a H) (hu : Point ν T M R (m+1) U)
    (hd : Diameter x D) (hm : 0 < m) (hi : Fintype.card I = m+1)
    (hr : Near D m x r) (hs : Separated m B η x r g) (s : Finset I)
    (q : I → Prop) [DecidablePred q] (flag : Bool) (j : Fin 2) (z : I) :
    ∃ t : Finset I → Cumulant.Tree I, (∀ A ∈ leftover g s, (t A).Fits A) ∧
      prediction (piece ν T M R (m+1) x q flag j z g s) n ≤
        ∏ A ∈ leftover g s, (localCost k B η a W c H U)^A.card *
          (t A).product R a x A * price ν R n (legs q flag A) := by
  let Y := fun (A : Finset I) (t : Cumulant.Tree I) =>
    (localCost k B η a W c H U)^A.card * t.product R a x A * price ν R n (legs q flag A)
  have hp (A : Cell g s) := local_tree hν hR ha hc hH hU hw h hl hu hd hm hi hr
    (cell_card hs A) (pivot_mem A) q flag j
  dsimp only at hp
  choose u ht ha' hi' using hp
  let t := fun A : Finset I =>
    if h : A ∈ leftover g s then u ⟨A,h⟩ else Classical.arbitrary (Cumulant.Tree I)
  have he (A : Cell g s) : t A = u A := dite_eq_left A.property
  have hn := h.step.trans_le h.long
  have hb := joint_estimate (I := Cell g s) (Y := fun A => Y A.val (u A))
    (F := fun A : Cell g s => body ν T M R (m+1) x q flag j A.val (pivot A))
    hn (h.inside hd hr z g s) hc (fun _ h => hcost _ (mem_filter.mp h).2)
    (h.clear hs z s) (fun _ => body_bounded ..) (fun A => located h (pivot_mem A))
    (fun A => mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (localCost_one ..)) _)
      (Real.exp_pos _).le) (price_pos hν hR hn _).le)
    (fun A h => ha' A (mem_filter.mp h).2)
    (fun A h => hi' A (lt_of_not_ge fun l => h (mem_filter.mpr ⟨mem_univ _,l⟩)))
  refine ⟨t,fun A hA => ?_,?_⟩
  · rw [show t A = u ⟨A,hA⟩ from he ⟨A,hA⟩]
    exact ht _
  · rw [piece_joint,← prod_coe_sort (leftover g s)]
    simp_rw [he]
    exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
