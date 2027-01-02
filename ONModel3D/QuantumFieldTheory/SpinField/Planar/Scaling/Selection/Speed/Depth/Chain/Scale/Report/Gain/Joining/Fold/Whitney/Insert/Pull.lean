module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Motion

/-! Sum the differentiated pullback after comparing the lower unnormalized experiment for each basis vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1400000

open Filter Asymptotics Finset Meet WordJet PowerSeries
open Selection.Path.Series (Family)
open Selection.Path.Move (Agree)
open Selection.Path.Secant (derivative)
open Meet.Green (Controlled)
open Lag.Recenter (Span row positive window_radius)
open scoped Classical Topology


open Meet.Trajectory (layer Growth)
open Meet.Resolvent (Sequence)
open Selection.Path (origin)
open Selection.Path.Move (Translates)
open Lag.Recenter (Follows row_zero)

variable {σ : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Filter σ} {g : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ} {s t j : σ → ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {δ : ℕ → X} {y z : σ → X}

variable [FiniteDimensional ℝ X]
    {I : Type} [Fintype I] (B : Module.Basis I ℝ X)
    {P Q : σ → I → X → Direction}

variable (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : g ≤ atTop)
    (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (hnext : (fun t => w (t+1)) =O[g] w)
    (hR : Meet.Trajectory.Growth g (fun n => layer (R n)))
    (h₀ : ∀ n, R n 0 = 0) (hf : Follows g w J R v)
    (hd : δ =O[g] w) (hv : BoundedCoeff g v)
    (hbase : ∀ n, origin (v n) = δ n)
    (ht : Tendsto (fun n => origin (v n).derivSeries) g (𝓝 0))
    (htr : Translates g w δ v (fun t => v (t+1)))

include hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr

theorem pull (h : Span f g w b s j)
    (hy : y =O[f] (w ∘ s)) (hz : ∀ᶠ u in f, ‖z u‖ ≤ 1)
    (hp : ∀ i, Controlled f (Lag.Recenter.radius (w ∘ s))
      (fun u => Arm.represent (P u i)))
    (hq : ∀ i, Controlled f (Lag.Recenter.radius (w ∘ s))
      (fun u => Arm.represent (Q u i)))
    (he : ∀ i, Small f (fun u => w (s u-j u)) (fun u => δ (s u-j u))
      (fun u => Arm.represent (P u i)) (fun u => Arm.represent (Q u i))) :
    Compared f (w ∘ s)
      (fun u => Lag.pull B (row R s j u) (P u) (δ (s u)+y u) (z u))
      (fun u => Lag.pull B (row R (fun u => s u+1) j u) (Q u) (y u) (z u)) := by
  have h₁ := h.earlier hw hJ
  have h₂ := (Contact.shifted hw hJ le_rfl).comp h.visit
  have hs := h.scale hw
  have ha : PositiveScale f (fun u => w (s u-j u)) :=
    ⟨h₁.eventually hw.pos,hw.zero.comp h₁⟩
  have hx := (hd.comp_tendsto h.visit).add hy
  have hm := arguments hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr h hy
  have hv₀ : z =O[f] fun _ => (1:ℝ) := IsBigO.of_norm_eventuallyLE hz
  have ht₀ := Lag.Recenter.tangent hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr h hy hv₀
  unfold Lag.pull
  refine Insert.sum (s := univ) ?_ hs
  intro i _
  have hf₀ := (he i).composed hs ha (h.speed hw hJ hu hn) (hd.comp_tendsto h₁)
    (hp i) (hq i) (h.control hw hR h.visit) (h.control hw hR h₂)
    (row_zero h₀ s j) (row_zero h₀ (fun u => s u+1) j) hx hy hm
  exact hf₀.mul (component B i hs (derivative_control h hw hR h.visit)
    (derivative_control h hw hR h₂) hx hy hz ht₀) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
