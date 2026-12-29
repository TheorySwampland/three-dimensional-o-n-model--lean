module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Moment

/-! # Recovery of the tested identity from the determinant

An updated marked word is itself an admissible dilation reference.
If the Ward sum is nonzero, one such reference has nonzero moment.
The exact dilation identity eliminates that case. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Scaling Selection FirstZero.Ball
open Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT (timeWardVariation hasCompactSupport_update)
open scoped Topology

open Trace (Motion)
open ConformalFieldTheory
open ConformalFieldTheory.Lattice (insert_linear)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {Δ : ℝ} {n : ℕ}

private theorem dilation_contact (μ : FieldLaw 2) (j : Separate.Test) :
    contact μ .dilation j = j.n * RealWord μ j.l j.f := by
  have hh (k : Fin j.n) : Function.update j.f k (Motion.dilation.mark (j.f k)) = j.f :=
    Function.update_eq_self k j.f
  simp only [contact,ConformalFieldTheory.Lattice.insert,Function.comp_apply,hh,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem tested (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ)
    (he : ∀ i j : Separate.Test, 0 < i.n → 0 < j.n → determinant μ i j = 0)
    {n : ℕ} (hn : 0 < n) (l : Fin n → Fin 2) :
    Ward.Tested μ Δ l := by
  let y : Config 2 n := fun k _ => k.val
  have hy : Function.Injective y := fun _ _ h =>
    Fin.ext (Nat.cast_injective (R := ℝ) (congrFun h 0))
  refine ⟨y,Set.univ,hy,univ_mem,?_⟩
  intro f hf hd _ g hg
  by_contra hne
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  let i : Separate.Test := ⟨n,l,f,hf,hd⟩
  let j : Separate.Test := ⟨n,l,Function.update f k (g k),
    hasCompactSupport_update hf hg k,Ward.separated_update hd hg k⟩
  obtain ⟨_, M, _, _, ht, _⟩ := analytic_cluster hν hS hp hμ
  have hu : g = (1:ℝ) • (Motion.special.transport ∘ f) + Δ • (Motion.special.mark ∘ f) := by
    funext t
    apply SchwartzMap.ext
    intro x
    rw [hg,Trace.Motion.special_apply]
    simp only [Pi.add_apply,Pi.smul_apply,Function.comp_apply,add_apply,smul_apply,
      smul_eq_mul,one_mul]
  have h₁ : transport μ .special i + Δ * contact μ .special i ≠ 0 := by
    apply ne_of_eq_of_ne _ hne
    change _ = ConformalFieldTheory.Lattice.insert μ l f g
    rw [hu,insert_linear ht.1,one_mul]
    rfl
  have h₂ : transport μ .dilation j + Δ * contact μ .dilation j = 0 := by
    rw [dilation_contact]
    change Observation.variation μ j.l j.f + Δ * _ = 0
    rw [Observation.variation_eq hν hS hp hμ hs]
    ring
  have h₃ : contact μ .dilation j ≠ 0 := by
    rw [dilation_contact]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hk
  have hd' := he i j hn hn
  rw [subtract_contact μ i j Δ,h₂,zero_mul,sub_zero] at hd'
  exact mul_ne_zero h₁ h₃ hd'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
