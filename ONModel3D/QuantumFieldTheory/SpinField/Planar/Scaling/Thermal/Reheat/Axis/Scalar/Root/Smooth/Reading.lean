module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Outer
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reading a tensor and a magnetic word on the negative half-space against
an arbitrary positive probe. Reindexing the outer spins preserves the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open Plate.Lattice (negative measured)
open StatisticalMechanics.Stiffness.Geometry (mem_move_box)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {X : ℕ → Table} {F : Entries} {D : ℝ} {n m : ℕ} {y : Config 2 n}

theorem reindex (h : Samples b a z X F D) (ha : Vanishing a)
    {x : Point 2} (l : Fin n → Fin 2) (hi : Function.Injective (Fin.cons x y))
    (e : Fin m ≃ Fin n) (i j : Fin 3) :
    F m (l ∘ e) (y ∘ e) i j x = F n l y i j x := by
  obtain ⟨hx,hy⟩ := Fin.cons_injective_iff.mp hi
  have hi' : Function.Injective (Fin.cons x (y ∘ e)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨k,hk⟩ => hx ⟨e k,hk⟩,hy.comp e.injective⟩
  have hmn : m = n := by simpa using Fintype.card_congr e
  refine tendsto_nhds_unique_of_eventuallyEq (h.placement ha _ hi' i j) (h.placement ha _ hi i j) ?_
  filter_upwards with k
  unfold entry
  refine congrArg₂ (· * ·) (congrArg ((z k).val ^ ·) hmn) ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact congrArg (_ * ·) (e.prod_comp fun r => (σ (Collision.cell (a k) (y r))).val (l r))

theorem Below.separated (hy : Below y) (p : Probe) :
    Function.Injective (Fin.cons (axisPoint (-1)) (Fin.append y p.position)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,Fin.append_injective_iff.mpr
    ⟨hy.injective,fun _ _ he => p.positive.2 (congrFun he 0),fun i j he => ?_⟩⟩
  · rintro ⟨k,hk⟩
    revert hk
    refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) k
    · rw [Fin.append_left] at hi
      have h := hy.1 i
      rw [hi] at h
      norm_num [axisPoint] at h
    · rw [Fin.append_right] at hi
      have h := p.positive.1 i
      rw [hi] at h
      norm_num [axisPoint] at h
  · have h := hy.1 i
    rw [he] at h
    linarith [p.positive.1 j]

def liftedWord (s t : Spacing) (W : Ω → ℝ) (l : Fin n → Fin 2) (v : Config 2 n)
    (σ : Ω) : ℝ :=
  t.val^n * (behind s W σ * ∏ i, (σ (Collision.cell s (v i))).val (l i))

def reading (F : Entries) (l : Fin n → Fin 2) (v : Config 2 n) (i j : Fin 3) (p : Probe) : ℂ :=
  F (n+p.n) (Fin.append l p.label) (Fin.append v p.position) i j (axisPoint (-1))

theorem Below.measured_word (hy : Below y) (h : Samples b a z X F D) (ha : Vanishing a)
    (l : Fin n → Fin 2) (i j : Fin 3) :
    measured b a z (fun k => liftedWord (a k) (z k) (X k i j) l y) (reading F l y i j) := by
  intro p
  have ht := h.placement ha (Fin.append l p.label) (hy.separated p) i j
  refine ((Complex.continuous_ofReal.tendsto _).comp ht).congr fun k => ?_
  apply congrArg (fun t : ℝ => (t : ℂ))
  dsimp only [Function.comp_apply,entry]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [liftedWord,Plate.Lattice.value,behind,pow_add,Fin.prod_univ_add,Fin.append_left,
    Fin.append_right]
  ring

theorem Below.negative_word (hy : Below y) (h : Samples b a z X F D) (ha : Vanishing a)
    (l : Fin n → Fin 2) (i j : Fin 3) :
    ∀ᶠ k in atTop, negative (liftedWord (a k) (z k) (X k i j) l y) := by
  classical
  filter_upwards [h.unit_bound ha i j,hy.windows ha] with k hk hw
  obtain ⟨hc,T,hT,hd⟩ := hk.1
  let w := Collision.cell (a k) ∘ y
  let U := Finset.univ.image w
  refine ⟨continuous_const.mul (hc.mul (Gaussian.Read.word_continuous l w)),T ∪ U,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hT x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact hw.1 u _ (mem_move_box.mpr fun t => by simp [w]; positivity)
  · intro σ τ he
    have he' := hd fun x hx => he x (Finset.mem_union_left U hx)
    unfold liftedWord
    rw [he']
    refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun u _ => ?_))
    exact congrArg (fun r : Spin 2 => r.val (l u))
      (he (w u) (Finset.mem_union_right T (Finset.mem_image_of_mem w (Finset.mem_univ u))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
end
