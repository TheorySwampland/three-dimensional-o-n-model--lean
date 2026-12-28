module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Resolve

/-! Remove the signed projection after passing the measured orbit to the stationary rows. -/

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

/-- Apply the stationary row equation to the very same limiting
trajectory which provides the detected time shift. -/
theorem Local.orbit [CompleteSpace F] [FiniteDimensional ℝ X] [l.NeBot]
    (hl : Local l b T L u) (hr : Compare.Response l n b m D r)
    (h : SplitRight G) (hρ : 0 < ρ)
    (hC : ‖(baseline L).comp (remove m v)‖ < 1)
    (hD : Separates G.anchor (feedback L u) ((baseline L).comp (remove m v)) D)
    (hn : Tendsto n l atTop) (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖(baseline L).comp (remove m v) - (baseline (b.posterior s i)).comp (remove m v)‖ +
        (‖first T-first (b.forward s i)‖ +
          ‖feedback L u-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hg : Growth l b.nonlinear) :
    ∃ p, Orbit.Motion l (reading E D) r p ∧
      Orbit.Solves (left T L u) (right L) (update T L u) p := by
  have ht (i : ℤ) (k : ℕ) (w) :
      Tendsto (fun s => b.nonlinear s i k w - b.nonlinear s 0 k w) l (𝓝 0) := by
    simpa only [sub_self] using (hl.converges i k w).sub (hl.converges 0 k w)
  obtain ⟨p,hp⟩ := Orbit.advance hr h hρ hC hD hn hd he hg hl.variations ht
  have hc : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) (left T L u)
      (nextLayer E ((baseline L).comp (remove m v))) (b.currentRow s) (restricted b m v s)
      (δ s) := he.mono fun _ hs => ⟨hs.1,Coupling.close hs.2⟩
  have hm (i : ℤ) (k : ℕ) (w) : m (p i k w).2 = 0 := by
    let H := m.comp (ContinuousLinearMap.snd ℝ E F)
    refine tendsto_nhds_unique ((H.continuous.tendsto _).comp (hp.limit i k w))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hr.tangent,hn.eventually_ge_atTop i.natAbs] with s hs hi
    exact (hs _ hi k w).symm
  refine ⟨p,hp,restore (Orbit.pass hn hd hc hg hl.converges hr.growth hp.limit ?_) hm⟩
  intro i
  filter_upwards [hr.equation i,hr.tangent,hn.eventually_ge_atTop (i+1).natAbs] with s hs h₀ hi
  intro k w
  exact (Mass.restore (h₀ _ hi k w) v).symm.trans (hs k w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
