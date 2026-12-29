module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Markov

/-! The whole-plane transfer glues three time-ordered quantum blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper)
open Scaling.Equator.Loop.Time.Light.Plane (Whole forward step)
open scoped ComplexInnerProductSpace

local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
  {A T B : Whole ν →L[ℂ] Whole ν}

theorem future_at_zero {V : Config → ℂ} (hV : Measurable[observed 2 (upper 0 1)] V) :
    Measurable[observed 2 (upper 0 0)] V := hV.mono (observed_mono (fun x hx => by
  change 1 ≤ x 0 at hx
  change 0 ≤ x 0
  omega)) le_rfl

theorem Block.future (Z : Block hν T) : Measurable[observed 2 (upper 0 0)] Z.value :=
  Z.measurable.mono (observed_mono Set.inter_subset_left) le_rfl

theorem Block.apply_project (Z : Block hν T) (V : Config → ℂ)
    (hV : Measurable[observed 2 (upper 0 1)] V) (hb : Bounded V) :
    project (readLp ν (fun σ => Z.value σ * V σ) (Z.future.mul (future_at_zero hV))
      (Z.bounded.mul hb)) = T (project (readLp ν V hV hb)) := by
  apply project_ext ν
  intro U hU bU
  have hU' : Measurable[observed 2 (lower 0 0)] U := hU.mono (observed_mono (fun x hx =>
    le_of_eq (show x 0 = 0 from hx))) le_rfl
  rw [project_inner,project_test ν U hU bU,readLp_inner]
  have he : readLp ν U hU' bU = readLp ν U hU bU :=
    Lp.ext ((readLp_ae ν U hU' bU).trans (readLp_ae ν U hU bU).symm)
  simpa only [mul_assoc,he] using Z.inserts U V hU' hV bU hb

theorem Block.project_value (Z : Block hν T) :
    project (readLp ν Z.value Z.future Z.bounded) = T (Ω(ν)) := by
  let O : Config → ℂ := fun _ => 1
  have hm : Measurable[observed 2 (upper 0 1)] O := measurable_const
  have hb : Bounded O := ⟨1,by simp [O]⟩
  have h := Z.apply_project O hm hb
  rw [project_one ν hm hb] at h
  have he : readLp ν (fun σ => Z.value σ * O σ) (Z.future.mul (future_at_zero hm))
      (Z.bounded.mul hb) = readLp ν Z.value Z.future Z.bounded := by
    apply Lp.ext
    filter_upwards [readLp_ae ν _ (Z.future.mul (future_at_zero hm)) (Z.bounded.mul hb),
      readLp_ae ν Z.value Z.future Z.bounded] with σ h₁ h₂
    exact h₁.trans ((mul_one (Z.value σ)).trans h₂.symm)
  rwa [he] at h

theorem Block.expect (Z : Block hν T) (V : Config → ℂ)
    (hV : Measurable[observed 2 (upper 0 1)] V) (hb : Bounded V) :
    (∫ σ, Z.value σ * V σ ∂ν.toMeasure) = ⟪T.adjoint (Ω(ν)),project (readLp ν V hV hb)⟫ := by
  let O : Config → ℂ := fun _ => 1
  have hm : Measurable[observed 2 (lower 0 0)] O := measurable_const
  have hO : Bounded O := ⟨1,by simp [O]⟩
  have h := Z.inserts O V hm hV hO hb
  rw [project_one ν hm hO,← ContinuousLinearMap.adjoint_inner_left] at h
  simpa only [O,star_one,one_mul] using h

theorem read_future_after (V : Config → ℂ) (m : ℕ) (hm : 0 < m)
    (hV : Measurable[observed 2 (upper 0 0)] V) :
    Measurable[observed 2 (upper 0 1)] (translate m V) := by
  apply (translate_upper hV m).mono _ le_rfl
  apply observed_mono
  intro x hx
  change (m:ℤ)+0 ≤ x 0 at hx
  change 1 ≤ x 0
  omega

theorem forward_step_pow (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) :
    forward hν ^ (2*m) = step hν ^ m := by rw [pow_mul,pow_two,step]

theorem triple (a : Block hν A) (z : Block hν T) (b : Block hν B) {l k : ℕ}
    (hl : 0 < l) (hk : 0 < k) :
    (∫ σ, a.value σ * translate (2*l:ℕ) z.value σ * translate (2*l+2*k:ℕ) b.value σ ∂ν.toMeasure) =
      ⟪A.adjoint (Ω(ν)),(step hν ^ l) (T ((step hν ^ k) (B (Ω(ν)))))⟫ := by
  let n := 2*k
  let m := 2*l
  let V := fun σ => z.value σ * translate n b.value σ
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  have hB := read_future_after b.value n hn b.future
  have hV : Measurable[observed 2 (upper 0 0)] V := z.future.mul (future_at_zero hB)
  have hb : Bounded V := z.bounded.mul (b.bounded.comp _)
  have hR := read_future_after V m hm hV
  have he : (fun σ => a.value σ * translate m z.value σ * translate (m+n:ℕ) b.value σ) =
      fun σ => a.value σ * translate m V σ := by
    funext σ
    rw [Nat.cast_add,← translate_add,mul_assoc]
    rfl
  change (∫ σ, a.value σ * translate m z.value σ * translate (m+n:ℕ) b.value σ ∂ν.toMeasure) = _
  rw [he,a.expect _ hR (hb.comp _),future_read hν m V hV hb hR]
  dsimp only [V]
  rw [z.apply_project _ hB (b.bounded.comp _),future_read hν n b.value b.future b.bounded hB,
    b.project_value,forward_step_pow,forward_step_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
