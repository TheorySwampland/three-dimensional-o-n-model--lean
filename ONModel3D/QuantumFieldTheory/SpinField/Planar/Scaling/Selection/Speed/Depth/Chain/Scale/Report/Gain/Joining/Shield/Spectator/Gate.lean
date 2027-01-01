module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the actual lattice inverse in each rank-one term. The two template families need replacements only on their own sides of the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {P Q : Set Site} {X Y U V Z : Observable}
    {K M L N : ℝ}

variable {I : Type} {f g v : I → Observable}

open Network.Eliminate.Wall (Test Outer channel erase)
open Network.Eliminate (low)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Cut.Lattice (gate erase_formula)
open scoped Ring RealInnerProductSpace
variable {Q₀ : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q₀ Δ d)] {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q₀ Δ d)} {F : κ → Test r} {G : κ → Outer}
    {b : Prop}

def Local (ν : ProbabilityMeasure Ω) (P : Set Site) (X : Observable) (K : ℝ) :=
  ∃ Y, Exchange ν P X Y ∧ ∀ σ, |Y σ| ≤ K

structure Treated (ν : ProbabilityMeasure Ω) (e : OrthonormalBasis κ ℝ (low Q₀ Δ d))
    (F : κ → Test r) (G : κ → Outer) (L : ℝ) : Prop where
  left : ∀ i, Local ν (box r) (F i).val L
  right : ∀ j, Local ν (box r : Set Site)ᶜ (G j).val L
  inverse : ‖(channel e ν F G)⁻¹ʳ‖ ≤ 2

theorem Treated.gate_bound (h : Treated ν e F G L) (i j : κ) :
    |gate e ν F G i j| ≤ 2 := by
  change |⟪e i,(channel e ν F G)⁻¹ʳ (e j)⟫| ≤ 2
  refine (abs_real_inner_le_norm ..).trans ?_
  rw [e.orthonormal.1,one_mul]
  exact ((channel e ν F G)⁻¹ʳ).le_of_opNorm_le_of_le h.inverse (e.orthonormal.1 j).le |>.trans_eq (mul_one _)

def expense (κ : Type) [Fintype κ] (L : ℝ) :=
  1 + (Fintype.card κ:ℝ) * ((Fintype.card κ:ℝ) * (2*L^2))

theorem expense_ge (κ : Type) [Fintype κ] (L : ℝ) : 1 ≤ expense κ L :=
  le_add_of_nonneg_right (by positivity)

theorem Treated.load [Nonempty I] (h : Treated ν e F G L)
    {x : I → Test r} (hx : Load ν (box r) v (fun i => (x i).val) b K)
    (hv : ∀ i, IsBoundedObservable (v i)) :
    Load ν (box r) v (fun i => (erase e ν F G (x i)).val) b (expense κ L * K) := by
  let term := fun j k i => rank ν (F j).val (G k).val (-gate e ν F G j k) (x i).val
  have hh (j k : κ) : Load ν (box r) v (term j k) b (2*L^2*K) := by
    obtain ⟨_,h₁,h₂⟩ := h.left j
    obtain ⟨_,h₃,h₄⟩ := h.right k
    exact hx.rank_term h₁ h₃ h₂ h₄ (by rw [abs_neg]; exact h.gate_bound j k)
  have hm := hx.add (Load.sum univ (fun j _ => Load.sum univ (fun k _ => hh j k) hv) hv) hv
  have he : (fun i => (erase e ν F G (x i)).val) =
      fun i => (x i).val + ∑ j, ∑ k, term j k i := by
    funext i σ
    simp only [erase_formula,Pi.add_apply,Finset.sum_apply,term,rank,Pi.smul_apply,smul_eq_mul,
      neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_comm ..
  rw [he]
  simpa only [sum_const,card_univ,nsmul_eq_mul,expense,add_mul,one_mul,mul_assoc] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
