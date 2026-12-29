module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Seal.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Choice

/-! At the first retained term the outer row loses all dependence
on the spins in the hole. The only remainder is the product of the
errors in every annulus, measured on the original critical state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian (betaChi)
open Recovery.Cell (information)

local notation "Ω" => SpinConfiguration 2

private theorem finite_eq (m : ℕ) : Mirror.finiteFace m = information (planeBox m : Set Site) := by
  unfold Mirror.finiteFace
  apply congrArg information
  ext x
  change (x 0 = 0 ∧ x ∈ box m) ↔ x ∈ planeBox m
  rw [planeBox,mem_filter,and_comm]

theorem fit {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) : Fits ν := by
  obtain ⟨η,hη,hproduct⟩ := free_product hν
  obtain ⟨k,hk⟩ := replacements hν hη
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp hk
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop t₀,eventually_ge_atTop 1] with h ht hh
  intro s _ o ho
  filter_upwards [eventually_subset_box (move o (box s))] with m hm Y hY ι inst A hA hp
  let n := Nat.log 32 (s/h)
  have hge (i : ℕ) : h ≤ scale h i :=
    Nat.le_mul_of_pos_right h (by positivity : 0 < (32:ℕ)^i)
  have hall (i : ℕ) := h₀ (scale h i) (ht.trans (hge i)) o
  dsimp only at hall
  choose a b hb using hall
  let f (i : ℕ) (j : Fin k) := entry o (scale h i) (a i j) (b i j)
  let r (i : ℕ) (σ : Ω) := 1 - ∑ j, f i j σ
  let prev (i : ℕ) (σ : Ω) := ∏ l ∈ range i, r l σ
  have hf (i) (j) : Bounded (f i j) :=
    entry_bounded _ _ ((hb i).1 j) ((hb i).2.1 j)
  have hr (i) : Bounded (r i) := (Bounded.const 1).sub (Bounded.sum univ (hf i))
  have hr' (i) : DependsOn (r i) (zone o (scale h i) : Set Site) := by
    intro σ τ he
    exact congrArg (1 - ·) (sum_congr rfl fun j _ =>
      entry_depends ((hb i).2.2.1 j) ((hb i).2.2.2.1 j) he)
  have he := hproduct hh o n r (fun i _ => hr i) (fun i _ => hr' i)
    (fun i _ => (hb i).2.2.2.2)
  have hv (i) : Bounded (prev i) := Bounded.prod _ hr
  have hprev (i) : DependsOn (prev i) (core o (scale h i) : Set Site) := by
    intro σ τ hx
    exact prod_congr rfl fun j hj =>
      (hr' j).mono (coe_subset.mpr (zone_subset_later_core o h (mem_range.mp hj))) hx
  let z (q : Fin (n*k)) (σ : Ω) :=
    prev (decode q).1.val σ * f (decode q).1.val (decode q).2 σ
  have hz (q) : Bounded (z q) := (hv _).mul (hf _ _)
  have hs (σ : Ω) : 1-prev n σ = ∑ q, z q σ := by
    apply telescope (n := n) (k := k) (fun i => r i σ) (fun i j => f i j σ)
    intro i _
    exact sub_sub_cancel _ _
  have hw (i : ι) := bounded_coordinates hA hp i
  refine assemble (m := m) (h := h) (p := o) (fun i => (hw i).1) hp
    (hv n) hz hs he ?_
  intro q
  let i := (decode q).1.val
  let j := (decode q).2
  have hi : i < Nat.log 32 (s/h) := (decode q).1.isLt
  have hi' := hh.trans (hge i)
  have reg := record_region hi' (scale_choice hh hi).1 hm (hge i) ho Y hY
  rw [finite_eq]
  exact entry_row (H := A) hν hi' reg (fun l => (hw l).1) (fun l => (hw l).2)
    ((hb i).1 j) ((hb i).2.1 j) (hv i) ((hb i).2.2.1 j)
    ((hb i).2.2.2.1 j) (hprev i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
