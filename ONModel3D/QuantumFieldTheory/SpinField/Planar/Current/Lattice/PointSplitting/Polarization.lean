module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Kernel
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Varying polarizations of the current

A mixed kernel is linear in the vector of each current. All derivatives
are therefore finite combinations of the kernels with coordinate vectors,
and they are jointly continuous in the positions and in the vectors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical Filter QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress.Fixed.Construction
open scoped Topology ContDiff

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {l : Fin n → Slot}

/-- The label of a slot with a given vector for the current. -/
def frozen : Slot → Point 2 → Label
  | .inl i, _ => spin i
  | .inr _, v => .inr ((), v)

/-- The vector carried by a slot at one index. Spins carry none. -/
def pole (k : ℕ) : Slot → Point 2
  | .inl _ => 0
  | .inr c => c.polarization k

theorem label_eq (k : ℕ) (l : Slot) : label k l = frozen l (pole k l) := by
  cases l <;> rfl

/-- The slots occupied by currents. -/
abbrev Marked (l : Fin n → Slot) : Type := {i : Fin n // (l i).isRight}

/-- Vectors on the current slots, extended by zero to the spins. -/
def fill (w : Marked l → Point 2) (i : Fin n) : Point 2 :=
  if h : (l i).isRight then w ⟨i, h⟩ else 0

def filled (w : Marked l → Point 2) (i : Fin n) : Label := frozen (l i) (fill w i)

theorem filled_restrict (w : Fin n → Point 2) :
    filled (l := l) (fun i => w i) = fun i => frozen (l i) (w i) := by
  funext i
  unfold filled fill
  by_cases h : (l i).isRight
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    obtain ⟨j, hj⟩ := Sum.isLeft_iff.mp (Sum.not_isRight.mp h)
    rw [hj]
    rfl

theorem filled_update [DecidableEq (Marked l)] (w : Marked l → Point 2) (i : Marked l)
    (v : Point 2) :
    filled (Function.update w i v) = Function.update (filled w) i.val (.inr ((), v)) := by
  funext j
  by_cases h : j = i.val
  · subst j
    have hi := i.property
    unfold filled fill
    rw [Function.update_self, dite_eq_left hi, Function.update_self]
    obtain ⟨c, hc⟩ := Sum.isRight_iff.mp hi
    rw [hc]
    rfl
  · rw [Function.update_of_ne h]
    unfold filled fill
    by_cases hj : (l j).isRight
    · rw [dite_eq_left hj, dite_eq_left hj, Function.update_of_ne fun he => h (congrArg Subtype.val he)]
    · rw [dite_eq_right hj, dite_eq_right hj]

/-- The values at distinct points as a multilinear function of the vectors. -/
def form (hG : ScalarCurrentKernel.IsConserved G) (l : Fin n → Slot) {x : Config 2 n}
    (hx : Function.Injective x) : MultilinearMap (RingHom.id ℝ) (fun _ : Marked l => Point 2) ℝ where
  toFun w := G n (filled w) x
  map_update_add' w i u v := by
    have h := (hG n (filled w) x hx i.val ()).1.map_add u v
    simp only [Function.update_eq_self] at h
    simpa only [filled_update] using h
  map_update_smul' w i c v := by
    have h := (hG n (filled w) x hx i.val ()).1.map_smul c v
    simp only [Function.update_eq_self] at h
    simpa only [filled_update, RingHom.id_apply] using h

theorem expand (hG : ScalarCurrentKernel.IsConserved G) (l : Fin n → Slot) {x : Config 2 n}
    (hx : Function.Injective x) (w : Marked l → Point 2) :
    G n (filled w) x = ∑ r : Marked l → Fin 3,
      (∏ i, w i (r i)) * G n (filled (l := l) fun i => axis (r i)) x := by
  have hw : w = fun i => ∑ j : Fin 3, w i j • axis j := by
    funext i j
    simp [axis, Finset.sum_apply, Pi.single_apply]
  change form hG l hx w = _
  conv_lhs => rw [hw]
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun r _ => (form hG l hx).map_smul_univ _ _

theorem derivatives_combination {ι : Type} [Fintype ι] (c : ι → ℝ) (F : ι → Config 2 n → ℝ)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) {x | Function.Injective x})
    (D : List (Fin n × Fin 3)) {y : Config 2 n} (hy : Function.Injective y) :
    partialDerivatives D (fun x => ∑ i, c i * F i x) y =
      ∑ i, c i * partialDerivatives D (F i) y := by
  induction D generalizing y with
  | nil => rfl
  | cons p D ih =>
    have he : partialDerivatives D (fun x => ∑ i, c i * F i x) =ᶠ[𝓝 y]
        fun x => ∑ i, c i * partialDerivatives D (F i) x :=
      ((isOpen_injective_config n).eventually_mem hy).mono fun _ h => ih h
    have hd (i : ι) : DifferentiableAt ℝ (partialDerivatives D (F i)) y :=
      ((contDiffOn_derivatives (hF i) D).differentiableOn (by simp)).differentiableAt
        ((isOpen_injective_config n).mem_nhds hy)
    change fderiv ℝ (partialDerivatives D _) y _ =
      ∑ i, c i * fderiv ℝ (partialDerivatives D (F i)) y _
    rw [he.fderiv_eq, fderiv_fun_sum fun i _ => (hd i).const_mul (c i)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [fderiv_const_mul (hd i)]; rfl

theorem derivatives_expand (hG : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (l : Fin n → Slot) (D : List (Fin n × Fin 3)) {y : Config 2 n} (hy : Function.Injective y)
    (w : Fin n → Point 2) :
    partialDerivatives D (G n fun i => frozen (l i) (w i)) y =
      ∑ r : Marked l → Fin 3, (∏ i, w i.val (r i)) *
        partialDerivatives D (G n (filled (l := l) fun i => axis (r i))) y := by
  rw [← derivatives_combination _ _ (fun r => hG.correlations.smooth n _) D hy]
  refine derivatives_eq_on_injective (fun x hx => ?_) D hy
  rw [← filled_restrict]
  exact expand hG.conserved l hx _

/-- Joint continuity in the positions and in all the vectors. -/
theorem tendsto_derivatives (hG : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (l : Fin n → Slot) (D : List (Fin n × Fin 3)) {y : Config 2 n} (hy : Function.Injective y)
    {x : ℕ → Config 2 n} (hx : Tendsto x atTop (𝓝 y)) {w : ℕ → Fin n → Point 2}
    {v : Fin n → Point 2} (hw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i))) :
    Tendsto (fun k => partialDerivatives D (G n fun i => frozen (l i) (w k i)) (x k)) atTop
      (𝓝 (partialDerivatives D (G n fun i => frozen (l i) (v i)) y)) := by
  have hopen := isOpen_injective_config n
  rw [derivatives_expand hG l D hy v]
  have h : Tendsto (fun k => ∑ r : Marked l → Fin 3, (∏ i, w k i.val (r i)) *
      partialDerivatives D (G n (filled (l := l) fun i => axis (r i))) (x k)) atTop
      (𝓝 (∑ r : Marked l → Fin 3, (∏ i, v i.val (r i)) *
        partialDerivatives D (G n (filled (l := l) fun i => axis (r i))) y)) := by
    refine tendsto_finsetSum _ fun r _ => Tendsto.mul ?_ ?_
    · exact tendsto_finsetProd _ fun i _ => (tendsto_pi_nhds.mp (hw i.val)) (r i)
    · exact ((contDiffOn_derivatives (hG.correlations.smooth n _) D).continuousOn.continuousAt
        (hopen.mem_nhds hy)).tendsto.comp hx
  refine h.congr' ?_
  filter_upwards [hx.eventually (hopen.eventually_mem hy)] with k hk
  exact (derivatives_expand hG l D hk (w k)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
