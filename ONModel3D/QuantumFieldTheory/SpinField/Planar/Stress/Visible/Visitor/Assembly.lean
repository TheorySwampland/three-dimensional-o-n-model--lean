module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Limit

/-!
# Building the inner packet on the original lattice

The center uses its given prediction exponent and every stress slot
uses the fixed-width prediction bound. The number of shells is fixed
while taking the lattice limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {Δ B ρ p C D E : ℝ}
    {n : ℕ → ℕ} {V : Local c n} {k m : ℕ} {bs : List (Point 2)}

theorem common_cost (hd : V.Degree p) (D E : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      (∀ᶠ j in atTop, prediction (V.X j) ⌊width k ρ * n j⌋₊ ≤ C * ρ ^ (-p)) ∧
      ∀ b : Point 2, D * ‖b‖ * (E * width k ρ ^ (-(3:ℝ))) ≤
        C * ρ ^ (-(3:ℝ)) * ‖b‖ := by
  obtain ⟨A,hA,hb⟩ := hd
  let d := scale k / 100
  have hd' : 0 < d := div_pos (scale_pos _) (by norm_num)
  let C := max (A * d ^ (-p)) (D * E * d ^ (-(3:ℝ)))
  refine ⟨C,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro ρ hρ hρ'
  have hw := width_pos k hρ
  have hw' : width k ρ < 1 := by linarith only [hρ',width_small k hρ]
  constructor
  · refine (hb _ hw hw').mono fun j hj => hj.trans ?_
    rw [width, Real.mul_rpow hd'.le hρ.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρ.le _)
  · intro b
    rw [width, Real.mul_rpow hd'.le hρ.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hρ.le _)) (norm_nonneg _))
    unfold d
    ring

theorem tested_split (hG : V.Profile ν z G) (hn : Tendsto n atTop atTop)
    {u : Config 2 bs.length} {w : Fin bs.length → ℝ} (hρ : 0 < ρ) (hu : u ∈ shell bs.length)
    (hw : ∀ i, w i ∈ Set.Ioo 0 (width bs.length ρ))
    (hf : ∀ i, Fits n z Δ B E (width bs.length ρ) (w i))
    (hD : 0 < D)
    (hA : ∀ i : Fin bs.length, ∀ j k : Fin 3,
      |polarization bs u i j k| ≤ D * ‖bs.get i‖)
    (hZ : ∀ᶠ j in atTop, prediction (V.X j) ⌊width bs.length ρ * n j⌋₊ ≤ C * ρ ^ (-p))
    (hc : ∀ b : Point 2, D * ‖b‖ * (E * width bs.length ρ ^ (-(3:ℝ))) ≤
      C * ρ ^ (-(3:ℝ)) * ‖b‖) :
    Tested ν z p C ρ bs u (split G c Δ B bs ρ w u) := by
  let r := width bs.length ρ
  have hr : 0 < r := width_pos _ hρ
  let ξ := polarization bs u
  let x (j : ℕ) := meshSite (n j - 1) ∘ sites ρ u
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 (sites ρ u)) :=
    ((tendsto_meshConfig _).comp (tendsto_sub_atTop_nat 1)).comp hn
  let T := fun j i => Shell.Visitor.physical Δ B z (mesh (n j))
    (Shell.Visitor.width (w i) (mesh (n j))) (ξ i)
  let X := fun j => (Fin.cons (V.X j) (T j) : Fin (bs.length+1) → Observable)
  have ht : ∀ᶠ j in atTop, ∀ i, prediction (T j i) ⌊r*n j⌋₊ ≤
      C * ρ ^ (-(3:ℝ)) * ‖bs.get i‖ := by
    apply eventually_all.mpr
    intro i
    exact ((hf i).bound (polarization_symm bs u i) (by positivity) (hA i)).mono
      fun _ h => h.trans (hc _)
  let P : Packet n (inner ρ u) (fun _ => r) (cost p C ρ bs) := {
    x := fun j => Fin.cons 0 (x j)
    q := fun j _ => ⌊r*n j⌋₊
    X := X
    place := by
      have h₀ (a : Spacing) : position a 0 = 0 := by funext i; simp [position]
      simp only [Stencil.position_cons,h₀]
      exact (Compact.withCenter_analytic _).continuousAt.tendsto.comp hx
    rad := fun _ => PointSource.fraction_limit hn hr
    bounded := by
      refine Eventually.of_forall fun j i => ?_
      cases i using Fin.cases with
      | zero => exact V.bounded j
      | succ i =>
        simp only [X,Fin.cons_succ]
        exact IsBoundedObservable.of_continuous (Shell.Visitor.physical_continuous ..)
    support := by
      filter_upwards [V.source.support_fraction hr,
        eventually_all.mpr (fun i => (hf i).support (ξ i))] with j hj hs i
      cases i using Fin.cases with
      | zero =>
        exact (V.support j).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hj))
      | succ i => simpa only [X,Fin.cons_succ] using! hs i
    cost := by
      filter_upwards [hZ,ht] with j hz' ht' i
      cases i using Fin.cases with
      | zero => exact hz'
      | succ i => simpa only [cost,X,Fin.cons_succ] using! ht' i
  }
  have he (j : ℕ) : P.value j = Compact.read V z Δ B ξ (x j) w j := by
    funext σ
    have hh : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by
      funext v
      simp [QFTInfra.LatticeMaximalCorrelation.translate]
    simp only [Packet.value_apply,P,X,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,hh,
      T,Compact.read]
  refine ⟨n,hn,P,?_⟩
  intro m l y hy
  simp only [he]
  exact Compact.split_limit hG hn ξ (fun i => (hw i).1) hx
    (((tendsto_meshConfig y).comp (tendsto_sub_atTop_nat 1)).comp hn)
    (clear_sites hρ hu hw hy) l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
