module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Weight

/-! Only the ordinary words need a lattice recovery estimate. The
last layer supplies the marked words at degree zero and all the positive
coefficients on the active labels. -/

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
    {ν : Collision.State} {hν : IsFreeBoundaryState betaChi ν}
    {a : ℕ → Spacing} {P : F.Tone → ℝ} {w L : ℕ → ℝ}

/-- Recovery of ordinary lattice moments at the terminal depth. -/
def Restores (l : Filter ℕ) (hν : IsFreeBoundaryState betaChi ν) (F : Flow.Frame κ)
    (a : ℕ → Spacing) (A : ℕ → ℝ) (N : ℕ → ℕ)
    (p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ) (P : F.Tone → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ A s → Flow.Plain t.val.val →
    ‖origin (p s (N s) t) - Identify.lattice hν (a s) t.val.val‖ ≤ K * exp (-c * N s) * P t

def endpoint (hν : IsFreeBoundaryState betaChi ν) (F : Flow.Frame κ)
    (hβ : 0 ≤ β) (a : ℕ → Spacing) (L : ℕ → ℝ) (N : ℕ → ℕ)
    (v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)) (s : ℕ) :=
  Identify.record hν F hβ (a s) (L s) (origin (v s (N s)))

theorem endpoint_zero (hν : IsFreeBoundaryState betaChi ν) (F : Flow.Frame κ)
    (hβ : 0 ≤ β) (a : ℕ → Spacing) (hL : L =ᶠ[l] A) (N : ℕ → ℕ)
    (v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)) :
    ∀ᶠ s in l, ∀ t, A s < (chart F).size t → (chart F).read t (endpoint hν F hβ a L N v s) = 0 := by
  filter_upwards [hL] with s hs t ht
  change A s < F.size t at ht
  change endpoint hν F hβ a L N v s t = 0
  simp only [endpoint,Identify.record_eq,hs,ite_eq_right (not_le.mpr ht)]

theorem Restores.terminal (ht : Restores l hν F a A N p P) (hβ : 0 ≤ β)
    (hP : ∀ t, P t ≤ load F 0 t) (hC : 1 ≤ C) (hr : Room l w A N) (hL : L =ᶠ[l] A)
    (h : Matches l (chart F) A N (weigh F β p) v C) :
    TerminalError l (chart F) (endpoint hν F hβ a L N v) A N v := by
  classical
  obtain ⟨c,hc,K,hK,h'⟩ := ht
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [h',h.last hC hr,hL] with s hs hf he t hu
  change F.size t ≤ A s at hu
  change ‖origin (v s (N s)) t - endpoint hν F hβ a L N v s t‖ ≤ _
  simp only [endpoint,Identify.record_eq,he,ite_eq_left hu]
  have hk := mul_nonneg hK (exp_pos (-c * N s)).le
  by_cases ht : Flow.Plain t.val.val
  · rw [ite_eq_left ht]
    have heq : origin (v s (N s)) t = (load F β t)⁻¹ * origin (p s (N s) t) := hf t hu
    simp only [heq,div_eq_inv_mul]
    change ‖(load F β t)⁻¹ * origin (p s (N s) t) -
      (load F β t)⁻¹ * Identify.lattice hν (a s) t.val.val‖ ≤ _
    rw [← mul_sub]
    exact normalize_drop hP hβ hk (hs t hu ht)
  rw [ite_eq_right ht,sub_self,norm_zero]
  exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end
