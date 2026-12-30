module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Record

/-! A common terminal estimate on ordinary and marked graphs allows
all measured constant terms to be used in the same formal series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

open Filter Network Meet.Weight
open scoped Topology
open Finset Real
open Critical NonGaussian
open Selection.Path (origin)

variable {κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {β δ C H : ℝ} {A : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone} {P : F.Tone → ℝ}
    {u : ℕ → ℝ} {d : ℕ → X} {ν : Collision.State} {a : ℕ → Spacing}

/-- Recovery of the actual reading after the last refinement. -/
def Returns (l : Filter ℕ) (F : Flow.Frame κ) (A : ℕ → ℝ) (N : ℕ → ℕ)
    (p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ) (P : F.Tone → ℝ)
    (r : ℕ → F.Tone → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ A s →
    ‖origin (p s (N s) t) - r s t‖ ≤ K * exp (-c * N s) * P t

theorem Returns.terminal (ht : Returns l F A N p P r) (hβ : 0 ≤ β)
    (hP : ∀ t, P t ≤ load F 0 t) (hC : 1 ≤ C) (hr : Room l u A N)
    (h : Matches l (chart F) A N (weigh F β p) v C) (hz : Records l F β A r z) :
    TerminalError l (chart F) z A N v := by
  obtain ⟨c,hc,K,hK,h'⟩ := ht
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [h',h.last hC hr,hz.active] with s hs hf he t hu
  change F.size t ≤ A s at hu
  change ‖origin (v s (N s)) t - z s t‖ ≤ _
  have heq : origin (v s (N s)) t = (load F β t)⁻¹ * origin (p s (N s) t) := hf t hu
  have hz' : z s t = (load F β t)⁻¹ * r s t := he t hu
  rw [heq,hz',← mul_sub]
  exact normalize_drop hP hβ (mul_nonneg hK (exp_pos _).le) (hs t hu)

theorem certified (hr : Room l u A N)
    (hβ : 0 < β) (hc : 1 ≤ F.cost) (hP : ∀ t, P t ≤ load F 0 t)
    (hC : 1 ≤ C) (hH : 0 ≤ H) (hb : Crude l F.size A N p C H)
    (hs : Steps l F A N p P) (ht : Returns l F A N p P r) (hz : Records l F β A r z)
    (hm : ∀ i, ∀ᶠ s in l, ∀ j ≤ N s, ∀ x, Measurable
      ((region F.size (A s) C j).indicator (fun t => p s j t i x))) :
    ∃ v, Matches l (chart F) A N (weigh F β p) v C ∧
      Data l (chart F) A N (raw (chart F) z A N v) z v := by
  have hw := weigh_crude hb hc hβ.le
  have hH' := add_nonneg hH (abs_nonneg (log (Flow.markPrice F.ratio.val)))
  obtain ⟨v,hv⟩ := assemble F.size_nonneg F.measurable_tone hH' hw (weigh_measurable β hm)
  exact ⟨v,hv,hv.data hC hH' hr (hs.sharp hP hβ) hw hz.zero (ht.terminal hβ.le hP hC hr hv hz)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end
