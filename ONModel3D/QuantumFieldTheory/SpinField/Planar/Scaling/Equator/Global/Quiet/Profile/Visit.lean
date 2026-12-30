module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Slope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Vector
import Mathlib.Tactic.Linarith

/-! Neighbourhoods for real logarithmic times. The slope of the smooth
unit lies in a fixed interval at all late times whose rescaled law is
close to a compact set of homogeneous clusters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set Real
open Stress.Fixed.Construction.Response (mesh)
open Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {F : Set (FieldLaw 2)} {G : ℝ → ℝ → Prop}

/-- The version of the neighbourhood lemma for a property of real times. -/
theorem times (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hG : ∀ {K L : ℝ} {t : ℝ}, K ≤ L → G K t → G L t) (hc : IsCompact F)
    (h : ∀ P ∈ F, ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P) →
      ∃ K : ℝ, ∀ᶠ i in atTop, G K (t i)) :
    ∃ K : ℝ, 0 < K ∧ ∃ O : Set (FieldLaw 2), IsOpen O ∧ F ⊆ O ∧ ∃ R₀ : ℕ, ∀ t : ℝ, R₀ ≤ width t →
      law ν S (probeUnit ν S p) (mesh (width t)) ∈ O → G K t := by
  obtain ⟨K,hK,O,ho,hF,R,hR⟩ := spread (G := fun K n => ∀ t, width t = n → G K t) hν hS hp
    (fun hle hx t ht => hG hle (hx t ht)) hc (fun P hP u hr => by
      by_contra hn
      push Not at hn
      have hx (n : ℕ) : ∃ i t, n ≤ i ∧ width t = u i ∧ ¬ G n t := by
        obtain ⟨i,⟨t,ht,hg⟩,hi⟩ := ((hn n).and_eventually (eventually_ge_atTop n)).exists
        exact ⟨i,t,hi,ht,hg⟩
      choose i t hi ht hg using hx
      have hi' : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
      have hu := hr.strict.tendsto_atTop.comp hi'
      have ht' : Tendsto t atTop atTop := by
        refine tendsto_exp_comp_atTop.mp (tendsto_atTop_mono (fun n => ?_)
          (tendsto_atTop_add_const_right atTop (-1) (tendsto_natCast_atTop_atTop.comp hu)))
        have hw := Nat.ceil_lt_add_one (exp_pos (t n)).le
        have he : (width (t n) : ℝ) = u (i n) := congrArg Nat.cast (ht n)
        change (width (t n) : ℝ) < _ at hw
        simp only [Function.comp_apply]
        linarith only [hw,he]
      have hl : Tendsto (fun n => law ν S (probeUnit ν S p) (mesh (width (t n)))) atTop (𝓝 P) :=
        (hr.limit.1.comp hi').congr fun n => by
          simp only [Function.comp_apply]
          rw [ht n,Sphere.Barrier.integer_eq (hr.pos _)]
      obtain ⟨K,hK⟩ := h P hP t ht' hl
      obtain ⟨n,hn,hk⟩ := (hK.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop K)).exists
      exact hg n (hG hk hn))
  exact ⟨K,hK,O,ho,hF,R,fun t ht hm => hR _ ht hm t rfl⟩

/-- The logarithmic slope of the unit is between zero and two. -/
@[expose] def Steady (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : Prop :=
  smooth ν (deriv bump) t ∈ Icc (-4:ℝ) 0

theorem steady (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : F ⊆ primaryLaws ν S p) (hc : IsCompact F) :
    ∃ O : Set (FieldLaw 2), IsOpen O ∧ F ⊆ O ∧ ∃ R₀ : ℕ, ∀ t : ℝ, R₀ ≤ width t →
      law ν S (probeUnit ν S p) (mesh (width t)) ∈ O → Steady ν t := by
  obtain ⟨_,_,O,ho,h,R,hR⟩ := times (G := fun _ t => Steady ν t) hν hS hp (fun _ h => h) hc
    fun P hP t ht hl => by
      obtain ⟨hQ,Δ,hs,_⟩ := hF hP
      have hd := (Sphere.calibrate hν hS hp hQ hs).1
      refine ⟨0,(slope_limit hν hS hp hQ hs ht hl).eventually (Icc_mem_nhds ?_ ?_)⟩
      · linarith only [hd.2]
      · linarith only [hd.1]
  exact ⟨O,ho,h,R,hR⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
