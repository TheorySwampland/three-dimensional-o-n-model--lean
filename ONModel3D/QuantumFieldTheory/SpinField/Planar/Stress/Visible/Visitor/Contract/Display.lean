module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Scale

/-!
# Positive widths represented by a finite magnetic prefix

Only a permutation of the magnetic entries is used when appending
the next pair to the inner magnetic word.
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

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

variable {k d : ℕ} {r t : ℝ} {X : Config 2 k} {w : Fin k → ℝ}

def Displays (P : Stack k r) (F : Reading) (Z : Config 2 k → Reading) : Prop :=
  ∀ u ∈ shell k, ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Beyond r y →
    Z u m l y = P.eval F u m l y

theorem Beyond.descend (hy : Beyond r y) (hr : 0 < r) : Beyond (r/4) y :=
  ⟨hy.1,fun j => by linarith [hy.2 j]⟩

theorem Displays.step (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    {bs : List (Point 2)} {w : Fin bs.length → ℝ} {P : Stack bs.length (r/4)}
    (hP : Displays P (reading G c) (normalized G c Δ B bs (ρ/4) w))
    (hρ : ρ/64 = r) (b : Point 2) (ht : t ∈ Set.Ioo 0 (r/100)) :
    Displays (P.extend Δ B b ht) (reading G c)
      (normalized G c Δ B (b::bs) ρ (Fin.cons t w)) := by
  intro u hu m l y hy
  rw [normalized_step,hρ, P.eval_extend hn hG Δ B b ht hu l hy]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := unit_moving (r := r) (by linarith [ht.1,ht.2]) (hu 0)
  have hz := (split_window ht hp hy i).1
  exact congrArg (outerWeight Δ B r t b i (u 0) * ·)
    (hP (Fin.tail u) (fun j => hu j.succ) (labels l i) hz)

theorem displays (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    (Δ B : ℝ) (bs : List (Point 2)) (hr : 0 < r) (hρ : ρ/64 = r) :
    ∀ᶠ w in successive bs.length, ∃ P : Stack bs.length r,
      Displays P (reading G c) (normalized G c Δ B bs ρ w) := by
  induction bs generalizing ρ r with
  | nil =>
    refine Eventually.of_forall fun w => ⟨empty r,?_⟩
    intro u _ m l y hy
    simp only [normalized,List.length_nil,mul_zero,pow_zero,one_mul,split_empty,
      Stack.eval,empty,Pi.one_apply,Pi.zero_apply,reading]
    change target G c l y = ∑ _ : Unit, target G c
      (Fin.append (0 : Fin 0 → Fin 2) l) (Fin.append (0 : Config 2 0) y)
    rw [Fintype.sum_unique]
    exact (target_empty hn hG l hy.1 0 0).symm
  | cons b bs ih =>
    apply eventually_step.mpr
    filter_upwards [ih (r := r/4) (ρ := ρ/4) (by positivity) (by linarith)] with w hw
    obtain ⟨P,hP⟩ := hw
    filter_upwards [Ioo_mem_nhdsGT (show 0 < r / 100 by positivity)] with t ht
    exact ⟨P.extend Δ B b ht, Displays.step hn hG hP hρ b ht⟩

def positive (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B t : ℝ) : Moving :=
  fun m A l x => Compact.split G c Δ B 1 ![A] ![x] ![t] m l

def Stack.insert (P : Stack k (r/4)) (T : Moving) (b : Point 2)
    (u : Config 2 (k+1)) : Reading :=
  fun m l y => ∑ j, P.factor j (Fin.tail u) *
    (r^4 * T (P.length+m) (strain (field b) (u 0)) (Fin.append (P.label j) l)
      (r • u 0) (Fin.append (P.point j (Fin.tail u)) y))

theorem Stack.eval_insert (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    (P : Stack k (r/4)) (Δ B : ℝ) (b : Point 2) (ht : t ∈ Set.Ioo 0 (r/100))
    {u : Config 2 (k+1)} (hu : u ∈ shell (k+1)) (l : Fin m → Fin 2) (hy : Beyond r y) :
    (P.extend Δ B b ht).eval (reading G c) u m l y =
      P.insert (positive G c Δ B t) b u m l y := by
  have hp := unit_moving (r := r) (by linarith [ht.1,ht.2]) (hu 0)
  rw [P.eval_extend hn hG Δ B b ht hu l hy]
  simp only [Stack.eval, Stack.insert,positive,Compact.split,Matrix.cons_val_zero,
    Finset.mul_sum,outerWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hi := (P.cluster j (Fin.tail u) (fun a => hu a.succ)).join
    (split_window ht hp hy i).1
  rw [target_across hn hG (P.label j) l i hi]
  ring

theorem Displays.insert (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    {bs : List (Point 2)} {w : Fin bs.length → ℝ} {P : Stack bs.length (r/4)}
    (hP : Displays P (reading G c) (normalized G c Δ B bs (ρ/4) w))
    (hρ : ρ/64 = r) (b : Point 2) (ht : t ∈ Set.Ioo 0 (r/100))
    {u : Config 2 (bs.length+1)} (hu : u ∈ shell (bs.length+1))
    (l : Fin m → Fin 2) (hy : Beyond r y) :
    normalized G c Δ B (b::bs) ρ (Fin.cons t w) u m l y =
      P.insert (positive G c Δ B t) b u m l y :=
  (Displays.step hn hG hP hρ b ht u hu l hy).trans
    (P.eval_insert hn hG Δ B b ht hu l hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
