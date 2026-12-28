module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Box

/-! The residual groups and the marked source are predicted
simultaneously. Only the nonempty residual sets are assigned trees,
and microscopic singleton factors are bounded before integrating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster

open Finset Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Dose.Cumulant (Near Packed fiber leftover corrected continuous_corrected
  branch branch_pos)
open Thermal.Dose.Prediction (Cell pivot pivot_mem cell_card activeSet observe observe_shift
  radius clear)
open Thermal.Dose.Induction (fee fee_pos thermal_shell)
open Stress.Fixed (IsBoundedObservable)
open Wall.Prediction (Probe Pin Local mixed front)

variable {I : Type} [Fintype I] [DecidableEq I] {B K n J k : ℕ} {T : ℕ → ℝ}
  {p : Pair} {X : Probe} {x : I → LatticeBond} {r : I → ℝ} {g : I → I}
  {a C H U D A η M : ℝ}

def part (T : ℕ → ℝ) (n J : ℕ) (X : Probe) (x : I → LatticeBond)
    (g : I → I) (S : Finset I) : ℝ :=
  ∫ σ, X σ * ∏ P ∈ leftover g S,
    corrected (XY.freeState betaChi) T 1 n J x P σ ∂vacuum

theorem factor [Nonempty I] (h : Geometry p B K n) (hx : ∀ i, x i ∈ bonds B K n)
    (hX : Local X (front B K n) M)
    (ha : 0 ≤ a) (hC : 0 < C) (hp : Pin C)
    (hD : 1 ≤ D) (hc : C * H ≤ D) (hu : U ≤ D)
    (hl : Thermal.Dose.Prediction.Local (XY.freeState betaChi) T 1 n J k a H)
    (hs : Thermal.Dose.Prediction.Single (XY.freeState betaChi) T 1 n J a U)
    (hk : 0 < k) (hA : 1 ≤ A) (hb : 64 * (k : ℝ) ≤ A) (hη : 0 < η)
    (h₁ : η ≤ Ring.width B K) (h₂ : A * (A+2)^J * η ≤ Ring.width B K)
    (hr : Near n J x r) (hg : Thermal.Dose.Cumulant.Separated J A η x r g)
    (hd : ∀ l, Packed A η x r (fiber g l)) (S : Finset I) :
    ∃ t : Finset I → Thermal.Dose.Cumulant.Tree I, (∀ P ∈ leftover g S, (t P).Fits P) ∧
      |part T n J X x g S| ≤ C * M *
        ∏ P ∈ leftover g S, fee k η a D ^ P.card * branch n a x r (t P) P := by
  let E := activeSet k A η x r g S
  let Z := fun P : Cell g S => (x (pivot P)).1
  let F := fun P : Cell g S => observe (Z P) (corrected (XY.freeState betaChi) T 1 n J x P.val)
  let m := fun P : Cell g S => radius A η x r P.val
  let W := fun P : Finset I => fun t : Thermal.Dose.Cumulant.Tree I =>
    fee k η a D ^ P.card * branch n a x r t P
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.fits.outer_steps
  have hf (P : Cell g S) : IsBoundedObservable (F P) :=
    (IsBoundedObservable.of_continuous (continuous_corrected ..)).translate _
  have hd' (P : Cell g S) : DependsOn (F P) (box (max 1 (m P)) : Set Site) :=
    thermal_shell (pivot_mem P) hk hb
  have hv (P : Cell g S) :
      ∃ t : Thermal.Dose.Cumulant.Tree I, t.Fits P.val ∧
        (P ∈ E → C * Stress.Fixed.prediction (F P) (m P) ≤ W P.val t) ∧
        (P ∉ E → ∀ σ, |F P σ| ≤ W P.val t) := by
    obtain ⟨t,ht,ha',hi⟩ := cell hn ha hC hD hc hu hl hs hk hb hη hr
      (cell_card hg P) (pivot_mem P)
    exact ⟨t,ht,fun hh => ha' (mem_filter.mp hh).2,
      fun hh => hi (lt_of_not_ge fun he => hh (mem_filter.mpr ⟨mem_univ _,he⟩))⟩
  choose u hv' ha' hi using hv
  let t := fun P : Finset I =>
    if h : P ∈ leftover g S then u ⟨P,h⟩ else Classical.arbitrary (Thermal.Dose.Cumulant.Tree I)
  have ht (P : Cell g S) : t P = u P := dite_eq_left P.property
  have hw (P : Cell g S) : 0 ≤ W P.val (u P) :=
    mul_nonneg (pow_nonneg (fee_pos k η a (zero_lt_one.trans_le hD)).le _) (branch_pos ..).le
  have hm := with_source (Y := fun P : Cell g S => W P.val (u P)) hp hC
    (Nat.succ_pos _) hX (clear S hk hA hg)
    (clearance h hx hA hη h₁ h₂ hr hg hd) hf hd' hw ha' hi
  refine ⟨t,fun P hP => ?_,?_⟩
  · rw [show t P = u ⟨P,hP⟩ from ht ⟨P,hP⟩]
    exact hv' _
  · simp only [mixed,F,Z,observe_shift] at hm
    simp_rw [part, ← prod_coe_sort (leftover g S),ht]
    exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster
