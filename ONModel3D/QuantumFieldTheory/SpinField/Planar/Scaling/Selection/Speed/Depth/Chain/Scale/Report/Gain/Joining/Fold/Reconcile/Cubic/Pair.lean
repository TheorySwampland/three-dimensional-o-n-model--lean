module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Estimate

/-! Combine the raw signed identity and the two genuine terminal comparisons.
Only bounded-length words enter, so a single exponential rate works throughout
the chosen depth interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Filter Finset Reference Network PowerSeries WordJet
open Recovery.Letter.Restart.Symmetry (Group3)
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Geometry (Ready scene)
open Contact (marks probe)
open TreeJet.Layout (budget)
open Survey (Index shell thickness)
open Meet.Weight (start)
open Real (exp)
open scoped Classical

variable {A X κ : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Expansion ℕ A X}
    {μ : Fin 2 → A → ℝ} {m G : ℕ} {K : Channel (width m) A}
    {g : Filter ℕ} {T : ℕ → ℕ} {B : ℕ → ℝ}
    {F : Flow.Frame κ} {b : Book κ} {ε D : ℝ}

def Pair (g : Filter ℕ) (F : Flow.Frame κ) (b : Book κ) (B : ℕ → ℝ) (T : ℕ → ℕ)
    (P : ℕ → ℕ → List Signal.Mark → X → Direction) (ε : ℝ) : Prop :=
  ∀ L k : ℕ, ∃ E ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ d : ℕ, ∀ᶠ s in g,
    ∀ t : F.Tone, F.size t ≤ B s → ∀ j ∈ Icc (Meet.Weight.start E (F.size t)) (T s), d ≤ j →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ w, Ready ε t j w → w.card ≤ L →
    ∀ a : Group3, testNorm k 1 (probe b P s j t x w -
      C (factor a (scene t) w) * probe b P s j (tone a t) x (w.map (motion a t).atom)) ≤ exp (-c*j)

set_option maxHeartbeats 2500000 in
theorem pair (hm : F.period = (width m:ℝ)) (hμ : Colored β μ)
    (hc : Retained g T β U)
    (hp : Lag.Puncture.Plain g T U K (fun j => shell m G (thickness 4 j)) μ F b B ε D)
    (he : ∀ k L, Shift.Estimate g T U m μ F b ε k L) :
    Pair g F b B T (Profile.sample (fun j => Survey.panel K (shell m G (thickness 4 j)) μ) U) ε := by
  intro L k
  obtain ⟨E,hE,σ,hσ,q,hq⟩ := he k L
  obtain ⟨d,hd⟩ := hp k 1 L
  obtain ⟨c,hc',r,hr⟩ := absorb hσ
  refine ⟨max D E,hE.trans (le_max_right ..),c,hc',max 1 (max q (max d r)),?_⟩
  filter_upwards [hd,hq,hc.whole k (budget m 1)] with s h₁ h₂ h₃ t ht j hj hj' x hx w hw hL a
  let p := motion a t
  let y := w.map p.atom
  have hy : Ready ε (tone a t) j y := p.ready hw
  obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
  have hj₂ := (Layer.later (F.size_nonneg t) (le_max_left D E)).trans hj₀
  have hj₃ := (Layer.later (F.size_nonneg t) (le_max_right D E)).trans hj₀
  have hj₄ : 1 ≤ j := by omega
  let S := box (Probe.size (budget m 1) j)
  have hm₁ : ∀ i : Index (marks b t j w), ((marks b t j w).get i).1 ∈ S :=
    included hj₄ (radius_mark hm b hw)
  have hm₂ : ∀ i : Index (marks b (tone a t) j y), ((marks b (tone a t) j y).get i).1 ∈ S :=
    included hj₄ (radius_mark hm b hy)
  have hm₃ : ∀ i : Index (p.ordered b j w), ((p.ordered b j w).get i).1 ∈ S :=
    included hj₄ (ordered_radius hm b hw p)
  have hu : (marks b (tone a t) j y).length ≤ L := by
    rw [Contact.marks_length,show y = w.map p.atom from rfl,Multiset.card_map]
    exact hL
  have hx₁ := h₁ t ht j (mem_Icc.mpr ⟨hj₂,hj₁⟩) (by omega) x hx w hw
    ((Contact.marks_length w).trans_le hL) S hm₁
  have hx₂ := h₁ (tone a t) (by rw [size]; exact ht) j
    (mem_Icc.mpr ⟨by rw [size]; exact hj₂,hj₁⟩) (by omega) x hx y hy hu S hm₂
  have hx₃ := h₂ (tone a t) j (mem_Icc.mpr ⟨by rw [size]; exact hj₃,hj₁⟩)
    (by omega) x hx y hy hu (p.ordered b j w) _ (p.close b hw)
    (p.ordered_bound hm b hw) S S hm₂ hm₃
  have hx₄ := (h₃ j (mem_Icc.mpr ⟨hj₄,hj₁⟩)).source hμ (p.perm b j w) x hm₁ hm₃
  rw [sign_marks a b hw] at hx₄
  exact (compare (abs_factor a (scene t) w) hx₁ hx₂ hx₃ hx₄).trans (hr j (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
