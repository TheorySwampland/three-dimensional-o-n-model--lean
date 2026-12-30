module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Vectors of the lattice plane given by bounded spin functions in a slab
of finite height and width. Transfer steps raise the slab. A finite matrix
on a patch of the plane is itself a bounded spin function on the two lowest
layers above that patch, so it keeps the class after one more step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate

open MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (lower upper)
open Recovery.Plane (face)
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (Bounded observe translate observe_step observe_congr
  project_one bounded_memLp)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole step)
open Equator.Plane (block mem_block place)
open Equator.Plane.Bridge (Config area)

private theorem wider {F : Config → ℂ} {A B : Set Site} (h : DependsOn F A)
    (hs : ∀ x ∈ A, x ∈ B) : DependsOn F B := h.mono hs

/-- Sites at heights from 1 to n within width q. -/
def zone (n q : ℕ) : Set Site := {x | 1 ≤ x 0 ∧ x 0 ≤ n ∧ |x 1| ≤ q ∧ |x 2| ≤ q}

/-- The vector is the plane projection of a bounded spin function of the zone. -/
def Reads (ν : ProbabilityMeasure Config) (n q : ℕ) (y : Whole ν) : Prop :=
  ∃ (F : Config → ℂ) (hm : Measurable F) (hb : Bounded F),
    DependsOn F (zone n q) ∧ observe ν F hm hb = y

theorem zone_mono {n q n' q' : ℕ} (hn : n ≤ n') (hq : q ≤ q') : zone n q ⊆ zone n' q' := by
  rintro x ⟨h₀,h₁,h₂,h₃⟩
  have hn' : (n:ℤ) ≤ n' := Int.ofNat_le.mpr hn
  have hq' : (q:ℤ) ≤ q' := Int.ofNat_le.mpr hq
  exact ⟨h₀,h₁.trans hn',h₂.trans hq',h₃.trans hq'⟩

variable {ν : ProbabilityMeasure Config} {n q : ℕ} {y : Whole ν}

theorem Reads.mono {n' q' : ℕ} (h : Reads ν n q y) (hn : n ≤ n') (hq : q ≤ q') :
    Reads ν n' q' y := by
  obtain ⟨F,hm,hb,hd,he⟩ := h
  exact ⟨F,hm,hb,hd.mono (zone_mono hn hq),he⟩

theorem reads_vacuum (n q : ℕ) :
    Reads ν n q (UniqueCFT.Entropy.Planar.vacuum face ν.toMeasure) := by
  have hb : Bounded (fun _ : Config => (1:ℂ)) := ⟨1,fun _ => by simp⟩
  exact ⟨fun _ => 1,measurable_const,hb,fun _ _ _ => rfl,
    project_one ν (A := Set.univ) measurable_const hb⟩

theorem Reads.add {z : Whole ν} (h : Reads ν n q y) (h' : Reads ν n q z) : Reads ν n q (y+z) := by
  obtain ⟨F,hm,⟨C,hC⟩,hd,rfl⟩ := h
  obtain ⟨G,hm',⟨C',hC'⟩,hd',rfl⟩ := h'
  have hb : Bounded (fun σ => F σ + G σ) :=
    ⟨C+C',fun σ => (norm_add_le _ _).trans (add_le_add (hC σ) (hC' σ))⟩
  refine ⟨_,hm.add hm',hb,fun σ τ hs => congrArg₂ (· + ·) (hd hs) (hd' hs),?_⟩
  exact map_add (lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto
    ((bounded_memLp ν hm ⟨C,hC⟩).toLp F) ((bounded_memLp ν hm' ⟨C',hC'⟩).toLp G)

theorem Reads.smul (c : ℂ) (h : Reads ν n q y) : Reads ν n q (c • y) := by
  obtain ⟨F,hm,⟨C,hC⟩,hd,rfl⟩ := h
  have hb : Bounded (fun σ => c * F σ) := ⟨‖c‖*C,fun σ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hC σ) (norm_nonneg _))⟩
  refine ⟨_,hm.const_mul c,hb,fun σ τ hs => congrArg (c * ·) (hd hs),?_⟩
  exact map_smul (lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto c
    ((bounded_memLp ν hm ⟨C,hC⟩).toLp F)

variable (hν : IsFreeBoundaryState betaChi ν)

private theorem lift {F : Config → ℂ} (hm : Measurable F) (hb : Bounded F)
    (hd : DependsOn F {x | 0 ≤ x 0 ∧ x 0 ≤ n ∧ |x 1| ≤ q ∧ |x 2| ≤ q}) {k : ℕ} (hk : 0 < k) :
    Reads ν (n+2*k) q ((step hν ^ k) (observe ν F hm hb)) := by
  have hu : Measurable[observed 2 (upper 0 0)] F :=
    measurable_observed hm (wider hd fun x hx => hx.1)
  refine ⟨translate (2*k:ℕ) F,hm.comp (continuous_shift _).measurable,hb.comp _,?_,
    observe_step hν k hu hb⟩
  intro σ τ hs
  refine hd fun x hx => hs _ ?_
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Pi.add_apply,Pi.single_eq_same]
    omega
  · simp only [Pi.add_apply,Pi.single_eq_same]
    omega
  · simpa using h₂
  · simpa using h₃

theorem Reads.step (h : Reads ν n q y) {k : ℕ} (hk : 0 < k) :
    Reads ν (n+2*k) q ((Plane.step hν ^ k) y) := by
  obtain ⟨F,hm,hb,hd,rfl⟩ := h
  exact lift hν hm hb (wider hd fun x hx => ⟨zero_le_one.trans hx.1,hx.2⟩) hk

private theorem both {F : Config → ℂ} {A B : Set Site} (h : DependsOn F A) (h' : DependsOn F B) :
    DependsOn F (A ∩ B) := by
  classical
  intro σ τ hs
  let η : Config := fun x => if x ∈ A then σ x else τ x
  refine (h fun x hx => (ite_eq_left hx).symm : F σ = F η).trans (h' fun x hx => ?_)
  by_cases ha : x ∈ A
  · exact (ite_eq_left ha).trans (hs x ⟨ha,hx⟩)
  · exact ite_eq_right ha

include hν in
/-- The spin function of a matrix is read next to its patch. -/
theorem kernel_near {s : Finset Equator.Plane.Bit} (M : Matrix _ _ ℂ)
    (hs : ∀ u ∈ area s, |u 1| ≤ (q:ℤ) ∧ |u 2| ≤ (q:ℤ)) :
    DependsOn (Assembly.kernel (s := s) M)
      {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ |x 1| ≤ ((q+1:ℕ):ℤ) ∧ |x 2| ≤ ((q+1:ℕ):ℤ)} := by
  have side (j : Fin 3) (h : ∀ u ∈ area s, |u j| ≤ (q:ℤ)) :
      DependsOn (Assembly.kernel M) {x : Site | |x j| ≤ ((q+1:ℕ):ℤ)} := by
    have h₁ := dependsOn_of_observed (Assembly.kernel_side M true j (-((q+1:ℕ):ℤ))
      fun u hu => by
        have := (abs_le.mp (h u hu)).1
        simp only [ite_true]
        push_cast
        omega)
    have h₂ := dependsOn_of_observed (Assembly.kernel_side M false j ((q+1:ℕ):ℤ)
      fun u hu => by
        have := (abs_le.mp (h u hu)).2
        simp only [Bool.false_eq_true,ite_false]
        push_cast
        omega)
    exact wider (both h₁ h₂) fun x hx => show |x j| ≤ _ from abs_le.mpr ⟨hx.1,hx.2⟩
  have h₀ := dependsOn_of_observed (Assembly.ordinary hν M).measurable
  exact wider (both h₀ (both (side 1 fun u hu => (hs u hu).1) (side 2 fun u hu => (hs u hu).2)))
    fun x hx => ⟨hx.1.1,hx.1.2,hx.2.1,hx.2.2⟩

/-- A finite matrix on a patch of width q followed by k transfer steps. -/
theorem Reads.insert {B : Finset UniqueCFT.Entropy.Sweep.Site} {K : ℝ} {T : Whole ν →L[ℂ] Whole ν}
    (hT : Edge.Fixed hν B K T) (hB : ∀ x ∈ B, |x 0| ≤ (q:ℤ) ∧ |x 1| ≤ (q:ℤ))
    (h : Reads ν n q y) {k : ℕ} (hk : 0 < k) :
    Reads ν (n+1+2*k) (q+1) ((Plane.step hν ^ k) (T y)) := by
  obtain ⟨d,M,-,rfl⟩ := hT
  obtain ⟨F,hm,hb,hd,rfl⟩ := h
  let Z := Assembly.ordinary hν M
  have hu : Measurable[observed 2 (upper 0 1)] F :=
    measurable_observed hm (wider hd fun x hx => hx.1)
  have hz : Measurable Z.value := Z.measurable.mono (observed_le 2 _) le_rfl
  have hk' : DependsOn Z.value
      {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ |x 1| ≤ ((q+1:ℕ):ℤ) ∧ |x 2| ≤ ((q+1:ℕ):ℤ)} := by
    refine kernel_near hν M fun u hu => ?_
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact hB i.1 (mem_block.mp hi).1
  have hp : observe ν (fun σ => Z.value σ * F σ) (hz.mul hm) (Z.bounded.mul hb) =
      Edge.digit hν (block d B) M (observe ν F hm hb) := by
    rw [MatrixAction.digit_eq_action]
    exact Z.apply_project F hu hb
  rw [← hp]
  refine lift hν _ _ (fun σ τ hs => congrArg₂ (· * ·) (hk' fun x hx => hs x ?_)
    (hd fun x hx => hs x ?_)) hk
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
    exact ⟨h₀,by omega,h₂,h₃⟩
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
    exact ⟨by omega,by omega,by omega,by omega⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate
end
