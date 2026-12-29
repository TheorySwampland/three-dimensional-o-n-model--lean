module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Reveal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Score
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage

/-! Finite labels measurable in a spin patch have approximations
read from its finite digit patterns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Filter StatisticalMechanics UniqueCFT.Entropy
open Recovery.Separation.Transfer
open Recovery.Plane (ProjectionTransport)
open Plane (Bit block)
open Plane.Bridge (Config)
open Plane.Bridge.Bits (table)
open Reveal (seen)
open Redraw (flag)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

private theorem projected {Ω : Type*} {D : ℕ → MeasurableSpace Ω} {U : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {ν : @Measure Ω m} [IsFiniteMeasure ν]
    (hU : ProjectionTransport ν ν ν (fun _ => id) id D U)
    {a : Ω → J} (h : ∀ i, MeasurableSet[U] (a ⁻¹' {i})) :
    ∃ b : ℕ → Ω → J, (∀ n i, MeasurableSet[D n] (b n ⁻¹' {i})) ∧
      ∀ i, Square ν (fun n x => flag i (b n x)) (fun x => flag i (a x)) := by
  let X (i : J) (x : Ω) := flag i (a x)
  have hm (i : J) : Measurable[U] (X i) :=
    Measurable.ite (h i) measurable_const measurable_const
  have hi (i : J) : MemLp (X i) 2 ν := by
    refine MemLp.of_bound ((hm i).mono hU.limit le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    change ‖flag i (a x)‖ ≤ 1
    unfold flag
    split_ifs <;> norm_num
  let p (n : ℕ) (x : Ω) (i : J) := (ν[X i | D n]) x
  have hp (n : ℕ) (i : J) : Measurable[D n] (fun x => p n x i) :=
    stronglyMeasurable_condExp.measurable
  have hS (i : J) : Square ν (fun n x => p n x i) (X i) := by
    have hX : Square ν (fun _ => X i) (X i) := by
      refine ⟨hi i,fun _ => hi i,?_⟩
      simpa only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),integral_zero]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    have hproj := hU.project (Z := fun _ => X i) (hi i) (fun _ => hi i) hX
    rw [condExp_of_stronglyMeasurable hU.limit (hm i).stronglyMeasurable
      ((hi i).integrable one_le_two)] at hproj
    exact hproj
  let fallback : J := Classical.ofNonempty
  exact ⟨fun n x => Redraw.Score.pick fallback (p n x),
    fun n => Redraw.Score.pick_fiber fallback (p n) (hp n),
    Redraw.Score.pick_square fallback (fun n i => (hp n i).mono (hU.le n) le_rfl) hS⟩

omit [Fintype J] [DecidableEq J] in
private theorem table_label {s : Finset Bit} {a : Config → J}
    (h : ∀ i, MeasurableSet[table s] (a ⁻¹' {i})) :
    ∃ b : Pattern s → J, ∀ x, b (observe s x) = a x := by
  classical
  let b (p : Pattern s) := if hp : ∃ x, observe s x = p then a hp.choose else Classical.ofNonempty
  refine ⟨b,fun x => ?_⟩
  have hp : ∃ y, observe s y = observe s x := ⟨x,rfl⟩
  have hword : ∀ i ∈ s, Plane.word hp.choose i = Plane.word x i := by
    intro i hi
    exact congrFun hp.choose_spec ⟨i,hi⟩
  have ha := ((h (a x)).2 hp.choose x hword).2 (Set.mem_preimage.mpr rfl)
  simpa only [b,dite_eq_left hp,Set.mem_preimage,Set.mem_singleton_iff] using ha

variable {ν : Measure Config} [IsProbabilityMeasure ν] {A P : Finset Sweep.Site}
    {a : Config → J}

/-- Approximate each label indicator in mean square under the original spin law. -/
theorem approx (h : ∀ i, MeasurableSet[seen ↑A] (a ⁻¹' {i})) :
    ∃ b : ∀ m, Pattern (block m A) → J,
      ∀ i, Square ν (fun m x => flag i (b m (observe (block m A) x))) (fun x => flag i (a x)) := by
  obtain ⟨c,hc,hS⟩ := projected (ν := ν) (Reveal.digits ν A) h
  choose b hb using fun m => table_label (hc m)
  exact ⟨b,fun i => by simpa only [hb] using hS i⟩

/-- Read a label on a patch from the two patterns on its inner and remaining sites. -/
theorem approx_split (hAP : A ⊆ P) (h : ∀ i, MeasurableSet[seen ↑P] (a ⁻¹' {i})) :
    ∃ b : ∀ m, Pattern (block m A) × Pattern (block m P \ block m A) → J,
      ∀ i, Square ν (fun m x => flag i (b m
        (observe (block m A) x,observe (block m P \ block m A) x))) (fun x => flag i (a x)) := by
  obtain ⟨c,hc⟩ := approx (ν := ν) h
  let e (m : ℕ) := Mutual.subsetSplit (Plane.block_mono (k := m) le_rfl hAP)
  have he (m : ℕ) (x : Config) :
      e m (observe (block m P) x) = (observe (block m A) x,observe (block m P \ block m A) x) :=
    rfl
  refine ⟨fun m p => c m ((e m).symm p),fun i => ?_⟩
  simpa only [← he,Equiv.symm_apply_apply] using hc i

private theorem cast_observe {s t : Finset Bit} (h : s = t) (x : Config) :
    cast (congrArg Pattern h) (observe s x) = observe t x := by
  cases h
  rfl

/-- Approximate a label measurable on the ring using only the digits in that ring. -/
theorem approx_ring (h : ∀ i, MeasurableSet[seen ↑(P \ A)] (a ⁻¹' {i})) :
    ∃ b : ∀ m, Pattern (block m P \ block m A) → J,
      ∀ i, Square ν (fun m x => flag i (b m (observe (block m P \ block m A) x)))
        (fun x => flag i (a x)) := by
  obtain ⟨c,hc⟩ := approx (ν := ν) h
  refine ⟨fun m p => c m (cast (congrArg Pattern (Plane.block_sdiff m P A).symm) p),fun i => ?_⟩
  convert hc i using 1
  funext m x
  exact congrArg (fun p => flag i (c m p)) (cast_observe (Plane.block_sdiff m P A).symm x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
