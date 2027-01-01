module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An arbitrary exterior test is an observation with a deterministic readout. It need not be sparse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {A : Type} [Fintype A] {S : Finset Site} {U V : Set Site}
    {Q : Model (↥S → A)} {k : ℕ} {r c d b e l : ℝ}
    {X Y X₁ Y₁ X₂ Y₂ : (↥S → A) → Direction}

namespace Kernel

variable {Ω I : Type} [Fintype I]

def reveal (p : Ω → I) : Kernel Ω I where
  prob x i := if p x = i then 1 else 0
  nonneg _ _ := by split <;> norm_num
  total x := by simp

theorem report_reveal (p : Ω → I) (f : I → Direction) :
    report (reveal p) f = f ∘ p := by
  funext x
  simp [report,reveal,apply_ite]

end Kernel

def restrictTo (a : A) (U : Set Site) (x : ↥S → A) (i : ↥S) :=
  if i.val ∈ U then x i else a

theorem report_exterior (a : A) (h : Local U X) :
    report (Kernel.reveal (restrictTo a U)) X = X := by
  rw [Kernel.report_reveal]
  funext x
  exact h _ _ fun i hi => ite_eq_left hi

theorem reveal_outside (a : A) (h : Disjoint U V)
    (y z : ↥S → A) (he : ∀ i : ↥S, i.val ∉ U → y i = z i) :
    (Kernel.reveal (restrictTo a V)).prob y = (Kernel.reveal (restrictTo a V)).prob z := by
  have hv : restrictTo a V y = restrictTo a V z := by
    funext i
    by_cases hi : i.val ∈ V
    · simp only [restrictTo,ite_eq_left hi,he i (fun hh => Set.disjoint_left.mp h hh hi)]
    simp only [restrictTo,ite_eq_right hi]
  funext i
  simp only [Kernel.reveal,hv]
  split <;> rfl

variable {I : Type} [Fintype I] {P : Kernel (↥S → A) I}

def Located (P : Kernel (↥S → A) I) (U : Set Site) :=
  ∀ y z, (∀ i : ↥S, i.val ∈ U → y i = z i) → P.prob y = P.prob z

omit [Fintype A] in
theorem Located.guard (h : Located P U) (f : I → Direction) (hc : 0 ≤ c)
    (hf : ∀ i, testNorm k r (f i) ≤ c) :
    Guard k r U (report P f) c := by
  refine ⟨hc,fun y z e => ?_,fun y => ?_⟩
  · simp only [report,h y z e]
  unfold report
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ =>
    (scaled ..).trans (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _))) ?_)
  simp only [abs_of_nonneg (P.nonneg _ _),← sum_mul,P.total,one_mul,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

/-! Replace a reading by its conditional prediction at one new ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {A : Type} [Fintype A] {S : Finset Site} {U V : Set Site}
    {Q : Model (↥S → A)} {k : ℕ} {r c d b e l : ℝ}
    {X Y X₁ Y₁ X₂ Y₂ : (↥S → A) → Direction}

variable {I J : Type} [Fintype I] [Fintype J] {P : Kernel (↥S → A) I}
    {T : Kernel (↥S → A) J} {δ η B : ℝ} {n : ℕ} {f : I → Direction}

structure Passage (Q : Model (↥S → A)) (k : ℕ) (r δ η : ℝ) (U : Set Site)
    (T : Kernel (↥S → A) J) (P : Kernel (↥S → A) I) : Prop where
  annulus : Located T U
  input : Located P U
  positive : ∀ o, 0 < Q.charge T o
  replacement : ∀ V : Set Site, Disjoint U V → ∃ a : A,
    Q.Accurate T P (Kernel.reveal (restrictTo a V)) k r δ η

theorem Passage.paired (h : Passage Q k r δ η U T P) (hδ : 0 ≤ δ) (hd : δ ≤ 1/2)
    (he : 0 ≤ η) (f : I → Direction) (hc : 0 ≤ c) (hf : ∀ i, testNorm k r (f i) ≤ c) :
    Pair Q k r U (report P f) (report T (Q.predict T P k r δ f)) (3*c) (η*c) := by
  refine ⟨(h.input.guard f hc hf).mono (Set.Subset.refl _) (by linarith only [hc]),
    h.annulus.guard _ (by positivity) (fun o => Q.predict_bound T P hδ hd f hf o (h.positive o)),
    mul_nonneg he hc,?_⟩
  intro V F l hv hF
  obtain ⟨a,ha⟩ := h.replacement V hv
  have hw := Q.replace T P _ ha f F hc hF.nonneg hf hF.bound
  rwa [report_exterior a hF.region,← mul_assoc] at hw

theorem Pair.passage (h : Pair Q k r U X (report P f) c e)
    (g : Passage Q k r δ η U T P) (hδ : 0 ≤ δ) (hd : δ ≤ 1/2)
    (he : 0 ≤ η) (hf : ∀ i, testNorm k r (f i) ≤ c) :
    Pair Q k r U X (report T (Q.predict T P k r δ f)) (3*c) (e+η*c) :=
  (h.mono (Set.Subset.refl _) (by linarith only [h.left.nonneg] : c ≤ 3*c) le_rfl).trans
    (g.paired hδ hd he f h.left.nonneg hf)

theorem Weight.passage (h : Weight Q k r U X (report P f) B η n)
    (g : Passage Q k r δ η U T P) (hδ : 0 ≤ δ) (hd : δ ≤ 1/2)
    (he : 0 ≤ η) (hB : 3 ≤ B) (hf : ∀ i, testNorm k r (f i) ≤ B^n) :
    Weight Q k r U X (report T (Q.predict T P k r δ f)) B η (n+1) := by
  have hb : 1 ≤ B := by linarith only [hB]
  have hc : 0 ≤ B := zero_le_one.trans hb
  refine (Pair.passage h g hδ hd he hf).mono (Set.Subset.refl _) ?_ ?_
  · rw [pow_succ, mul_comm (B^n)]
    exact mul_le_mul_of_nonneg_right hB (pow_nonneg hc n)
  rw [show η*(n:ℝ)*B^n+η*B^n = η*((n+1:ℕ):ℝ)*B^n by push_cast; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_succ _)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
