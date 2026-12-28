module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Tensor

/-! Only the two signed reflections and the exchange of
components are needed from an invariant spin tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open NonGaussian.Pairing
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ} {z : Point 2}

open Uniqueness.Rank.Radial hiding step
variable {m : ℕ} {c : Spin.Color m → ℝ}

theorem signs (hc : Spin.Invariant c) (e : Equiv.Perm (Fin 2)) (s : Fin 2 → Bool)
    (l : Spin.Color m) :
    c l = (∏ i, Color.coeff s (l i)) * c (e ∘ l) := by
  rw [hc (Color.action e s) l,Finset.sum_eq_single (e ∘ l)]
  · refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    change Color.action e s (EuclideanSpace.single (l i) 1) (e (l i)) = _
    erw [Color.action_single,PiLp.smul_apply,PiLp.single_eq_same]
    simp
  · intro j _ hj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    apply mul_eq_zero_of_left
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change Color.action e s (EuclideanSpace.single (l i) 1) (j i) = _
    erw [Color.action_single,PiLp.smul_apply,PiLp.single_eq_of_ne 2 hi _,smul_zero]
  exact fun h => (h (Finset.mem_univ _)).elim

theorem exchange (hc : Spin.Invariant c) (l : Spin.Color m) (e : Equiv.Perm (Fin 2)) :
    c l = c (e ∘ l) := by
  simpa [Color.coeff,direction] using signs hc e (fun _ => true) l

theorem colors (hc : Spin.Invariant c) {l : Spin.Color m} (hl : c l ≠ 0) :
    Even m ∧ ∏ i, Color.coeff ![true,false] (l i) = 1 := by
  have he (s : Fin 2 → Bool) : ∏ i, Color.coeff s (l i) = 1 :=
    mul_right_cancel₀ hl ((signs hc (Equiv.refl _) s l).symm.trans (one_mul _).symm)
  refine ⟨?_,he _⟩
  by_contra hn
  have hm : Odd m := Nat.not_even_iff_odd.mp hn
  have ht : (-1:ℝ)^m = 1 := by simpa [Color.coeff,direction] using he (fun _ => false)
  rw [hm.neg_one_pow] at ht
  norm_num at ht

def contracted (K : Kernel 2) (Δ : ℝ) (a : Spin.Test) : Magnetic K Δ :=
  ∑ l, a.c l • vector (magneticExtension K) Δ (Spin.recolor a.a l)

def neutral (K : Kernel 2) (Δ : ℝ) : Submodule ℝ (Magnetic K Δ) :=
  (Submodule.span ℝ (Set.range (contracted K Δ))).topologicalClosure

theorem real_step (a : Spin.Test) {l : Spin.Color a.a.length} (hl : a.c l ≠ 0)
    (hz : radius z = 1/2) : realWord (step hz 0 (Spin.recolor a.a l)) := by
  obtain ⟨he,hc⟩ := colors a.fixed hl
  constructor
  · change Odd (a.a.length + 1)
    exact he.add_one
  change (∏ i, Color.coeff ![true,false] ((Fin.cons (0:Fin 2) l :
    Fin (a.a.length+1) → Fin 2) i)) = 1
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,hc,mul_one]
  norm_num [Color.coeff,direction]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
