module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Power

/-! # Assembly of the two averaged finite tests -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

open Discrete.Cover (partition Template interval levels)
open Discrete (price testError changeError signal)

variable {U : Raw} {k : ℕ} {C E C' E' t₀ κ L : ℝ} {hn : 0 < i.n}

theorem Circuits.mono (hw : Circuits ν a U p i s q h M r E) (he : E ≤ E') :
    Circuits ν a U p i s q h M r E' := by
  obtain ⟨D,l,B,hU,hf,hg,hw⟩ := hw
  exact ⟨D,l,B,hU,hf,hg,fun P hp =>
    (hw P hp).trans (mul_le_mul_of_nonneg_left he (mul_nonneg zero_le_two a.property.le))⟩

theorem Shell.mono (hs : Shell ν a U p i hn s q h k m M r t₀ t κ L C E)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hC' : C ≤ C') (hE' : E ≤ E') :
    Shell ν a U p i hn s q h k m M r t₀ t κ L C' E' := by
  intro hM
  obtain ⟨b,u,v,hf,hg⟩ := hs hM
  refine ⟨b,u,v,hf.mono ?_ hC hE le_rfl hC' hE',hg.mono ?_ hC hE le_rfl hC' hE'⟩
  · exact fun x _ => add_nonneg ((NonGaussian.Mesh.input_of_free hν).positive i.n u x)
      (pow_nonneg (Singular.unit_pos hν a).le _)
  exact fun x _ => add_nonneg
    (mul_nonneg ((NonGaussian.Mesh.input_of_free hν).positive 2 v x)
      (Singular.profile_nonneg a k x))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Singular.growth_nonneg a k x)) (sq_nonneg _))

theorem tests (hν : IsFreeBoundaryState betaChi ν)
    (hM : 0 < M) (ho : 8 * wordRadius a h ≤ M) (hq : 0 < q)
    (hm : 8 ≤ m) (hr : 3*r ≤ m) (hH : 4*m+4 ≤ wordRadius a h)
    (hJ : ∀ x ∈ nodes ν a s p q, 4*m+4 ≤ pairRadius a h x)
    (hf : ∀ x ∈ points ν a i, Layout m (wordRadius a h) M x)
    (hg : ∀ x ∈ nodes ν a s p q, Layout m (pairRadius a h x) M x)
    (hw : Circuits ν a U p i s q h M r (C*E))
    (hs : Shell ν a U p i hn s q h k m M r t₀ t κ L C E) :
    ∃ (b : Template) (u : Fin i.n → Fin 2) (v : Fin 2 → Fin 2),
      Singular.Test (partition a m M b) ν U i.l (points ν a i) (weight ν a i.f)
        (Singular.word ν i.n a u) (price U) t₀ t κ interval L C E ∧
      Singular.Test (partition a m M b) ν U (fun _ => 0) (nodes ν a s p q) (pairWeight ν a s p q)
        (Singular.pair ν k a v) (price U) t₀ t κ interval L C E := by
  obtain ⟨D,l,B,hU,h₁,h₂,hb⟩ := hw
  obtain ⟨b,u,v,hu,hv⟩ := hs hM
  have ha : 0 < 2 * a.val := mul_pos two_pos a.property
  refine ⟨b,u,v,
    ⟨wordWindow a m M hM hn h r,fun x hx => (hf x hx).coordinates a hn (wordField a h r) b,
      ?_,hu⟩,
    ⟨pairWindow a m M hM h r,fun x hx => (hg x hx).coordinates a (by decide) (pairField a h r) b,
      ?_,hv⟩⟩
  · have h₀ := hb (mainProbe ν a D i h M r) (Set.mem_insert ..)
    rw [← main_work hν hU h₁ hn hM hm hH hr hf,abs_mul,abs_of_pos ha,
      mul_le_mul_iff_right₀ ha] at h₀
    exact h₀
  have h₀ := hb (referenceProbe ν a D s p q h M r) (Set.mem_insert_of_mem _ rfl)
  rw [← reference_work hν hU h₂ hq hM hm ho hr hg hJ,abs_mul,abs_of_pos ha,
    mul_le_mul_iff_right₀ ha] at h₀
  exact h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
