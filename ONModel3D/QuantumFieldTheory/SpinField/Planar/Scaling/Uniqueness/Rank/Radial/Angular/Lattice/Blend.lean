module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Gram

/-! For an angular product one may conjugate the front table or the
back table. The two conventions give the same real matrix element.
An empty second table removes the angular product altogether. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate


open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)

variable {α : ℝ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Kernel 2} {Δ : ℝ}


theorem cosine_negate {n : ℕ} (K : Kernel 2) (Δ : ℝ) (z : Config 2 n) (q : Fin n → Bool) :
    cosine K Δ z (fun i => !(q i)) = cosine K Δ z q := by
  unfold cosine
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [reverse_product,Complex.conj_re]

def empty : Sheet :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

@[simp] theorem empty_read (ξ : Probe) : ξ.read empty = 1 := by
  change (∏ i : Fin 0, ξ.unit (Fin.elim0 i)) •
    test (charge (Fin.elim0 : Fin 0 → Bool) (ξ.site ∘ Fin.elim0)) = 1
  rw [charge,Fin.prod_univ_zero,Fin.prod_univ_zero,one_smul]
  ext x
  rw [test_apply]
  rfl

namespace Track

variable (A : Track α X) (B : Track α Y) (h : A.Apart B)

private theorem value_join (K : Kernel 2) (Δ : ℝ) (x : X) (y : Y) (b : Bool) :
    ((A.join B h b).sheet (x,y)).value K Δ =
    ((A.sheet x).mass Δ * (B.sheet y).mass Δ) •
      cosine K Δ (Fin.append (A.z x) (B.z y)) (Fin.append A.q (B.reverse b).q) := by
  rw [Sheet.value_eq]
  have hm : ((A.join B h b).sheet (x,y)).mass Δ =
      (A.sheet x).mass Δ * (B.sheet y).mass Δ := by
    change (∏ i, Buffer.mass Δ (Fin.append (A.z x) (B.z y) i)) = _
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    rfl
  rw [hm]
  rfl

theorem blend_eq (K : Kernel 2) (Δ : ℝ) (x : X) (y : Y) :
    A.blend B h K Δ (x,y) = ((A.sheet x).mass Δ * (B.sheet y).mass Δ) •
      Initial.join K Δ A.q B.q (A.z x) (B.z y) := by
  rw [blend,value_join,value_join,← smul_add,smul_comm,Initial.join]
  have he : Fin.append A.q (fun j => !(B.q j)) =
      fun i => !(Fin.append (fun i => !(A.q i)) B.q i) := by
    funext i
    cases i using Fin.addCases with
    | left j => simp only [Fin.append_left,Bool.not_not]
    | right j => simp only [Fin.append_right]
  have ht : (B.reverse true).q = (fun j => !(B.q j)) := rfl
  have hf : (B.reverse false).q = B.q := rfl
  rw [hf,ht,he,cosine_negate]

theorem empty_apart : A.Apart (fixed α empty Unit) :=
  ⟨1,fun _ _ _ j => Fin.elim0 j⟩

theorem blend_empty (h₀ : A.Apart (fixed α empty Unit)) (g : Geometry K Δ) (x : X) :
    A.blend (fixed α empty Unit) h₀ K Δ (x,()) = (A.sheet x).value K Δ := by
  rw [blend_eq,Sheet.value_eq]
  have he : ((fixed α empty Unit).sheet ()).mass Δ = 1 := by
    change (∏ i : Fin 0, Buffer.mass Δ (Fin.elim0 i)) = 1
    rw [Fin.prod_univ_zero]
  let e := finCongr (Nat.add_zero A.n)
  have hr {T : Type} (w : Fin A.n → T) (p : Fin 0 → T) : Fin.append w p = w ∘ e := by
    funext i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; rfl
    | right j => exact Fin.elim0 j
  have ht : (1/2:ℝ) + 1/2 = 1 := by norm_num
  rw [he,mul_one,Initial.join]
  change _ • ((1/2:ℝ) • (cosine K Δ (Fin.append (A.z x) (Fin.elim0 : Config 2 0))
    (Fin.append A.q (Fin.elim0 : Fin 0 → Bool)) + cosine K Δ
      (Fin.append (A.z x) (Fin.elim0 : Config 2 0))
      (Fin.append (fun i => !(A.q i)) (Fin.elim0 : Fin 0 → Bool)))) = _
  simp only [hr]
  rw [Initial.cosine_reindex g _ (A.good x) e,
    Initial.cosine_reindex g _ (A.good x) e,cosine_negate]
  rw [smul_add,← add_smul,ht,one_smul]
  rfl

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
