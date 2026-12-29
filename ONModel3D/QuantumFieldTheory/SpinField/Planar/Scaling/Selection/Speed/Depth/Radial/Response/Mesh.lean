module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Response.Anchor
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Critical Filter MeasureTheory NonGaussian Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Submodule ℝ E} {z : ℝ → E} {Y : ℝ → FieldLaw 2} {Q : FieldLaw 2}
    {b : ℝ → ℝ} {t₀ η β γ s₀ ℓ B C : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- The motion is read using the real cost originally assigned to
the mesh. Both the measuring time and the true peak converge to the
same field. The trapping step only uses the two fixed translates. -/
theorem PeakReading.mesh
    (h : PeakReading (law ν S (probeUnit ν S p) ∘ spacing) Q b t₀ η γ U z)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hβ' : β < 1) (hγ : β < γ) (hη : 0 < η)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (hH : Envelope (exponential b t₀ η) ℓ)
    (hv : ∀ i, Bound (exponential b t₀ η) β (measurement ν S p i ∘ spacing))
    (hC : 0 < C) (hz : ∀ᶠ u in atTop, ‖z u‖ ≤ C*(exponential b t₀ η u + error β u))
    (s₀ : ℝ) :
    MeshReading (visit ν S p Q s₀ ℓ) (cost (exponential b t₀ η) β s₀ ℓ)
      (error β ∘ time s₀ ℓ) U (z ∘ time s₀ ℓ) := by
  intro n hn hh
  let t (j : ℕ) := time s₀ ℓ (n j)
  have ht' : Tendsto n atTop atTop := hn.mono_right inf_le_left
  have ht : Tendsto t atTop atTop := (tendsto_time s₀ hℓ).comp ht'
  have ha (i : ℕ) : error β (t i) ≤ exponential b t₀ η (t i) := by
    have hi : 2 * error β (t i) ≤ exponential b t₀ η (t i) + error β (t i) := hh i
    linarith only [hi]
  obtain ⟨s,hs,_,hm,htop,herr⟩ := Source.choose hη hb hB hβ hβ' hγ ht ha
  have hQ := witness hν hS hp hℓ hβ hβ' hη hb hB hH hv hn hs ha hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp herr
  let a := fun i : ℕ => i+N
  have ha' : StrictMono a := fun _ _ h => Nat.add_lt_add_right h N
  have he (i : ℕ) : error γ (s (a i)) ≤ b (s (a i)) :=
    hN _ (Nat.le_add_left N i)
  obtain ⟨k,hk,v,hvU,hv0,hv⟩ := h (s ∘ a) (hs.comp ha'.tendsto_atTop)
    (fun i => htop (a i)) he (hQ.1.comp ha'.tendsto_atTop)
  let f := a ∘ k
  have hf : StrictMono f := ha'.comp hk
  have hsf : Tendsto (s ∘ f) atTop atTop := hs.comp hf.tendsto_atTop
  have htf : Tendsto (t ∘ f) atTop atTop := ht.comp hf.tendsto_atTop
  have hp (i : ℕ) : 0 < b ((s ∘ f) i) := (error_pos _ _).trans_le (he (k i))
  obtain ⟨R,hR,hnear⟩ := anchored hη hb hB hβ hβ' hC hz hsf htf hp
    (fun i => ha (f i)) (fun i => hm (f i)) hv0 hv
  obtain ⟨g,hg,r,hr,hratio⟩ := scale_limit hη hb hB hsf hp
    (t := t ∘ f) (fun i => ha (f i)) hnear (fun i => hm (f i))
  refine ⟨f ∘ g,hf.comp hg,r⁻¹ • v,U.smul_mem _ hvU,smul_ne_zero (inv_ne_zero hr.ne') hv0,?_⟩
  intro j
  have hu := shift_offset (n := n ∘ f) (s := s ∘ f) (s₀ := s₀) (ℓ := ℓ)
    (ht'.comp hf.tendsto_atTop) hnear j
  have hshift := bounded_shift (t := fun i => time s₀ ℓ (Depth.move j ((n ∘ f) i)))
    (s := s ∘ f) (b := b) (z := z) hv
    (add_nonneg hR.le (abs_nonneg (ℓ * j))) hu
  exact rescale (z := fun i => z (time s₀ ℓ (Depth.move j (n (f (g i))))))
    (b := fun i => b (s (f (g i)))) (a := fun i => cost (exponential b t₀ η) β s₀ ℓ (n (f (g i))))
    (hshift.comp hg.tendsto_atTop) hratio hr (fun i => hp (g i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
