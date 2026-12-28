module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Flat

/-!
# Families of flat deletion groups inside a common box

A reflected copy counts as another disjoint group. Keeping both
labels avoids changing the normalization of any factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold

open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

structure Family (K : Type) where
  bonds : K → Finset LatticeBond
  sites : K → Finset Site

namespace Family

def sub (P : Family K) (u : T → K) : Family T :=
  ⟨P.bonds ∘ u, P.sites ∘ u⟩

def join (P : Family K) (Q : Family T) : Family (K ⊕ T) :=
  ⟨Sum.elim P.bonds Q.bonds, Sum.elim P.sites Q.sites⟩

abbrev Good (P : Family K) (L n m : ℕ) : Prop := Pack L 2 n m P.bonds P.sites

def Within (P : Family K) (A : Set Site) : Prop := ∀ a, ∀ x ∈ P.sites a, x ∈ A

variable {P : Family K} {Q : Family T}

theorem Good.sub (h : P.Good L n m) {u : T → K} (hu : Function.Injective u) :
    (P.sub u).Good L n m :=
  ⟨fun a => h.endpoints (u a), fun a => h.inside (u a),
    fun a => h.flat (u a), fun _ _ hne => h.apart (hu.ne hne)⟩

theorem Good.grow {R : ℕ} (h : P.Good L n m) (hR : L ≤ R) :
    P.Good R n m :=
  ⟨h.endpoints, fun a => (h.inside a).trans (Cut.box_subset (Nat.mul_le_mul_right n hR)),
    h.flat, h.apart⟩

theorem Good.join (h : P.Good L n m) (h' : Q.Good L n m)
    (hs : ∀ a, ∀ x ∈ P.sites a, ∀ b, ∀ y ∈ Q.sites b, (m : ℝ) ≤ ‖x-y‖) :
    (P.join Q).Good L n m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (a | b)
    · exact h.endpoints a
    · exact h'.endpoints b
  · rintro (a | b)
    · exact h.inside a
    · exact h'.inside b
  · rintro (a | b)
    · exact h.flat a
    · exact h'.flat b
  · rintro (a | b) (c | d) hne
    · exact h.apart (fun he => hne (congrArg Sum.inl he))
    · exact fun x hx => hs a x hx d
    · exact fun y hy x hx => (hs c x hx b y hy).trans_eq (norm_sub_rev _ _)
    · exact h'.apart (fun he => hne (congrArg Sum.inr he))

theorem Within.join {A : Set Site} (h : P.Within A) (h' : Q.Within A) :
    (P.join Q).Within A := by
  rintro (a | b)
  · exact h a
  · exact h' b

variable [Fintype K]

def value (P : Family K) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Observable :=
  Move.word ν P.bonds

def mean (P : Family K) (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Observable) :=
  ∫ σ, f σ * P.value ν σ ∂ν.toMeasure

variable [Fintype T]

theorem value_sub (P : Family K) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (u : T ≃ K) (σ : SpinConfiguration 2) :
    (P.sub u).value ν σ = P.value ν σ :=
  Fintype.prod_equiv u (fun t => Door.factor ν (P.bonds (u t)) σ)
    (fun a => Door.factor ν (P.bonds a) σ) fun _ => rfl

theorem value_join (P : Family K) (Q : Family T) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (σ : SpinConfiguration 2) :
    (P.join Q).value ν σ = P.value ν σ * Q.value ν σ := by
  rw [value, Move.word, Fintype.prod_sum_type]
  rfl

end Family

theorem far {x y : Site} (h : x i + (m : ℤ) ≤ y i) : (m : ℝ) ≤ ‖x - y‖ := by
  have hx : (m : ℤ) ≤ |x i - y i| :=
    le_trans (by omega : (m : ℤ) ≤ -(x i - y i)) (neg_le_abs _)
  refine le_trans ?_ (norm_le_pi_norm (x - y) i)
  rw [Pi.sub_apply, Int.norm_eq_abs]
  exact_mod_cast hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold
end
