module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Compare

/-!
# Canonical representatives of positive-width tests

Only the physical locations and width are fixed while the mesh is
removed. The same construction applies to a moving position selected
at a later diagonal stage.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}

/-- The one-stress reading as a function of all freely varying positions. -/
def finite (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ) (A : Tensor)
    (l : Fin m → Fin 2) (t : ℝ) (v : Config 2 (m+1)) : ℝ :=
  split G c Δ B 1 ![A] ![v 0] ![t] m l (Fin.tail v)

/-- The positive-width limit is initially known only at the reflection probes. -/
def value (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ) (A : Tensor)
    (l : Fin m → Fin 2) (v : Config 2 (m+1)) : ℝ :=
  active G c Δ B A l (v 0) (Fin.tail v)

theorem jet_finite (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ) (A : Tensor)
    (l : Fin m → Fin 2) (t : ℝ) (v : Config 2 (m+1)) (I : List (Fin m × Fin 3)) :
    jet (finite G c Δ B A l t) I v =
      derivatives I (split G c Δ B 1 ![A] ![v 0] ![t] m l) (Fin.tail v) := by
  simp only [jet, finite, Fin.cons_zero, Fin.tail_cons]

def grid (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n)
    (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor) (l : Fin m → Fin 2)
    (I : List (Fin m × Fin 3)) (t : ℝ) (v : Config 2 (m+1)) (j : ℕ) : ℝ :=
  test (mesh (n j)) (full ν Z z Δ B A l j (Shell.Visitor.width t (mesh (n j)))) I v

theorem grid_limit (hG : Z.Profile ν z G) (hn : Tendsto n atTop atTop)
    {v : Config 2 (m+1)} (ht : 0 < t) (hsep : Clear ![v 0] ![t] (Fin.tail v))
    (I : List (Fin m × Fin 3)) :
    Tendsto (grid ν Z z Δ B A l I t v) atTop (𝓝 (jet (finite G c Δ B A l t) I v)) := by
  rw [jet_finite]
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hu := Stencil.tendsto_site ha (tendsto_const_nhds (x := v 0))
  have hv := Stencil.tendsto_config ha (tendsto_const_nhds (x := (Fin.tail v : Config 2 m)))
  exact (fixed (Δ := Δ) (B := B) hG hn ht hsep A l I hu hv).congr
    fun j => by simp only [grid, test, full_pin, Function.comp_apply]

theorem clear_moving {t : ℕ → ℝ} {u : ℕ → Config 2 (m+1)} {v : Config 2 (m+1)}
    (ht : Tendsto t atTop (𝓝[>] 0)) (hv : v ∈ domain m) (hu : Tendsto u atTop (𝓝 v)) :
    ∀ᶠ j in atTop, Clear ![u j 0] ![t j] (Fin.tail (u j)) := by
  have he (w : Config 2 (m+1)) (hw : w ∈ domain m) :
      Function.Injective (withCenter (Fin.cons (w 0) (Fin.tail w))) := by
    rw [Fin.cons_self_tail]
    exact hw
  obtain ⟨hx, hxy, _⟩ := injective_withCenter_cons.mp (he v hv)
  have h0 : Tendsto (fun j => 2*t j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ht.mono_right nhdsWithin_le_nhds).const_mul 2
  have hx' := (tendsto_pi_nhds.mp hu 0)
  have hxy' : ∀ᶠ j in atTop, ∀ i : Fin m, 2*t j < dist (u j 0) (u j i.succ) :=
    eventually_all.mpr fun i => h0.eventually_lt (hx'.dist (tendsto_pi_nhds.mp hu i.succ))
      (dist_pos.mpr (hxy i))
  filter_upwards [ht.eventually self_mem_nhdsWithin, hu.eventually ((open_domain m).eventually_mem hv),
    h0.eventually_lt hx'.norm (norm_pos_iff.mpr hx), hxy'] with j hj hs hd hd'
  have hy := (injective_withCenter_cons.mp (he (u j) hs)).2.2
  refine clear_of_gap hy (fun i => ?_) (fun i => ?_) (fun i k => ?_) ?_
  · fin_cases i
    exact hj
  · fin_cases i
    exact hd
  · fin_cases i
    exact hd' k
  exact fun i k hik => (hik (Subsingleton.elim _ _)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
