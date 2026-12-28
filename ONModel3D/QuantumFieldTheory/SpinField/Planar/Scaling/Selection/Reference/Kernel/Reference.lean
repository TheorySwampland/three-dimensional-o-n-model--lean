module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Normalized

/-! Create a visit-independent reference on the actual stationary background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel

open Filter Meet Meet.Green Meet.Resolvent Meet.Posterior Meet.Trajectory Meet.Coupling
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {b : Base ι E F}

variable {X S U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ι → ℕ} {m : F →L[ℝ] ℝ} {u v : F}
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {D : F →L[ℝ] X} {δ a : ι → ℝ} {ρ K : ℝ}
    {P : E →L[ℝ] X} {T : FormalMultilinearSeries ℝ E E}
    {L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {G : Potential S U (first T) P ρ K}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}

variable {p q : ℤ → FormalMultilinearSeries ℝ X (E × F)}

def stationary (hT : T 0 = 0) (hu : baseline L u = u) : Base ℕ E F where
  law _ _ := u
  forward _ _ := T
  posterior _ _ := L
  centered _ _ := hT
  exact _ _ := hu

/-- Construct a reference before choosing any approach. Its constant
background is the measured stationary law, and only the inverse
window is exhausted. -/
theorem reference [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ X] [CompleteSpace X]
    (hT : T 0 = 0) (hu : baseline L u = u) (h : SplitRight G) (hρ : 0 < ρ)
    (hm : m u = 1) (hv : m v = 1)
    (h₀ : ∀ d, m (baseline L d) = m d) (h₁ : ∀ k w d, m (L (k+1) w d) = 0)
    (hC : ‖(baseline L).comp (remove m v)‖ < 1)
    (hD : Separates G.anchor (feedback L u) ((baseline L).comp (remove m v)) D) :
    ∃ r p, Compare.Response atTop id (stationary hT hu) m D r ∧
      Orbit.Motion atTop (reading E D) r p ∧ Normalized T L u m D p := by
  let t := stationary hT hu
  have mass : Mass t m := ⟨fun _ _ => hm,fun _ _ => h₀,fun _ _ => h₁⟩
  have hQ : Mild atTop t.law := Mild.const _ u
  have hf : Growth atTop t.forward := fun k => Mild.const _ (T k)
  have hr : Growth atTop t.posterior := fun k => Mild.const _ (L k)
  have hl : Local atTop t T L u :=
    ⟨fun _ _ _ => tendsto_const_nhds,fun _ _ _ => tendsto_const_nhds,
      fun _ _ _ _ => tendsto_const_nhds⟩
  have he : ∀ᶠ s : ℕ in atTop, 0 ≤ (0:ℝ) ∧ ∀ i ∈ interval (id s),
      ‖(baseline L).comp (remove m v) - (baseline (t.posterior s i)).comp (remove m v)‖ +
        (‖first T-first (t.forward s i)‖ +
          ‖feedback L u-feedback (t.posterior s i) (t.law s (i+1))‖) ≤ 0 := by
    simp [t,stationary]
  obtain ⟨r,hs⟩ := Compare.generate (δ := fun _ => 0) (n := id)
    h hρ mass hv hC hD tendsto_const_nhds he hQ hf hr tendsto_id hl.variations
  obtain ⟨p,hp,ho⟩ := hl.orbit (δ := fun _ => 0) hs h hρ hC hD tendsto_id
    tendsto_const_nhds he (t.growth hQ hf hr)
  exact ⟨r,p,hs,hp,normalized tendsto_id hs hp ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
