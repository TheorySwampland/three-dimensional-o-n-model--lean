module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Generate

/-! Recover detector time translation from the original moving posterior equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit

open Filter Meet Meet.Green Meet.Resolvent Meet.Posterior Meet.Trajectory Meet.Coupling
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {b : Base ι E F}

variable {X S U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ι → ℕ} {m : F →L[ℝ] ℝ} {u : F}
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {D : F →L[ℝ] X} {δ a : ι → ℝ} {ρ K : ℝ}
    {P : E →L[ℝ] X} {T : Potential S U A P ρ K}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}

/-- The posterior is projected only on the signed component of the linear
equation. The limiting motion still applies to the unprojected readings. -/
theorem advance [CompleteSpace F] [FiniteDimensional ℝ X] [l.NeBot]
    (hr : Compare.Response l n b m D r) (h : SplitRight T) (hρ : 0 < ρ)
    (hC : ‖C.comp (remove m u)‖ < 1) (hD : Separates T.anchor B (C.comp (remove m u)) D)
    (hn : Tendsto n l atTop) (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C.comp (remove m u) - (baseline (b.posterior s i)).comp (remove m u)‖ +
        (‖A-first (b.forward s i)‖ + ‖B-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hg : Growth l b.nonlinear) (hv : Compare.Variations l b)
    (ht : ∀ i k v, Tendsto (fun s => b.nonlinear s i k v - b.nonlinear s 0 k v) l (𝓝 0)) :
    ∃ p, Motion l (reading E D) r p := by
  obtain ⟨_,γ,hγ,_,K',hK,_,T',hh,hD'⟩ := Coupling.build h hρ hC hD
  have hc : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) (current A B)
      (nextLayer E (C.comp (remove m u))) (b.currentRow s) (restricted b m u s) (δ s) :=
    he.mono fun _ hs => ⟨hs.1,Coupling.close hs.2⟩
  obtain ⟨Q,hQ⟩ := homogeneous hg (hv.nonlinear 0) ht
  refine motion hh.modes hD' hγ hK.le hn hd hc hg hQ b.one hr.growth hr.zero hr.limit hr.pin ?_
  intro i
  filter_upwards [hr.equation i,hr.tangent,hn.eventually_ge_atTop (i+1).natAbs] with s hs h₀ hi
  intro k v
  exact (Mass.restore (h₀ _ hi k v) u).symm.trans (hs k v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit
end
