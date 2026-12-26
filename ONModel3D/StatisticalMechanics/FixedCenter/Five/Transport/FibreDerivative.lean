module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Fibre
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! A derivative at a singleton fibre. The maximizer of any coordinate can be used
in the inverse derivative argument, even if neighbouring fibres are not singletons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set
open scoped Topology

variable {ι : Type*} {S : Set ((ι → ℝ) × (ι → ℝ))}
  {f r w : ((ι → ℝ) × (ι → ℝ)) → ι → ℝ} {z : (ι → ℝ) × (ι → ℝ)}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- Every selection is continuous at a point with a unique partner. -/
private theorem continuous_selection (hS : IsCompact S) (hf : Continuous f)
    (hi : f z ∈ interior (f '' S)) (hu : ∀ b ∈ S, f b = f z → b = z)
    (u : E → P) (h : ∀ x ∈ f '' S, u x ∈ S ∧ f (u x) = x) :
    ContinuousAt u (f z) := by
  have he := h (f z) (interior_subset hi)
  rw [ContinuousAt, hu _ he.1 he.2]
  intro t ht
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp ht
  have hD : IsClosed (f '' (S ∩ Vᶜ)) := ((hS.inter_right hVo.isClosed_compl).image hf).isClosed
  have hn : f z ∈ (f '' (S ∩ Vᶜ))ᶜ := by
    rintro ⟨b, ⟨hb, hn⟩, he⟩
    exact hn ((hu b hb he).symm ▸ hzV)
  change ∀ᶠ x in 𝓝 (f z), u x ∈ t
  filter_upwards [hD.isOpen_compl.mem_nhds hn, mem_interior_iff_mem_nhds.mp hi] with x hx hx'
  apply hV
  by_contra ho
  exact hx ⟨u x, ⟨(h x hx').1, ho⟩, (h x hx').2⟩

theorem fibreMax_unique (hS : IsCompact S) (hf : Continuous f) (hr : Continuous r)
    (hz : z ∈ S) (hu : ∀ b ∈ S, f b = f z → b = z) :
    (fun i => fibreMax S f (fun b => r b i) (f z)) = r z := by
  ext i
  obtain ⟨b, hb, e, h⟩ := fibreMax_mem hS hf ((continuous_apply i).comp hr) (mem_image_of_mem _ hz)
  obtain rfl := hu _ hb e
  exact h.symm

variable [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ} {X Y : (ι → ℝ) → ι → ℝ}

/-- Compute the derivative of the extremal readings by inverting a regular
parametrization. Only local uniqueness at the base point is required. -/
theorem hasFDerivAt_fibreMax (hS : IsCompact S) (hf : Continuous f)
    (hr : Continuous r) (hw : Continuous w) (hi : f z ∈ interior (f '' S))
    (hu : ∀ b ∈ S, f b = f z → b = z)
    (hX : ∀ b ∈ S, X (w b) = f b) (hY : ∀ b ∈ S, Y (w b) = r b)
    (hM : IsUnit M.det) (hx : HasFDerivAt X (linear M) (w z))
    (hy : HasFDerivAt Y (linear N) (w z)) :
    HasFDerivAt (fun x i => fibreMax S f (fun b => r b i) x) (linear (N * M⁻¹)) (f z) := by
  classical
  refine hasFDerivAt_pi'.mpr fun i => ?_
  have ht (x : E) (h : x ∈ f '' S) := fibreMax_mem hS hf ((continuous_apply i).comp hr) h
  let u := fun x => if h : x ∈ f '' S then (ht x h).choose else z
  have hs (x : E) (hx : x ∈ f '' S) :
      u x ∈ S ∧ f (u x) = x ∧ r (u x) i = fibreMax S f (fun b => r b i) x := by
    dsimp only [u]
    rw [dite_eq_left hx]
    exact (ht x hx).choose_spec
  have hc := continuous_selection hS hf hi hu u
    (fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩)
  have h0 := hs (f z) (interior_subset hi)
  have e : (w ∘ u) (f z) = w z := congrArg w (hu _ h0.1 h0.2.1)
  have hleft : X ∘ (w ∘ u) =ᶠ[𝓝 (f z)] id := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with x hx
    exact (hX _ (hs x hx).1).trans (hs x hx).2.1
  rw [← e] at hx hy
  have hinv := derivative_inverse (hw.continuousAt.comp hc) hx hM hleft
  have h := hy.comp (f z) hinv
  rw [← linear_mul] at h
  apply (hasFDerivAt_pi'.mp h i).congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with x hx
  exact (hs x hx).2.2.symm.trans (congrFun (hY _ (hs x hx).1).symm i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
