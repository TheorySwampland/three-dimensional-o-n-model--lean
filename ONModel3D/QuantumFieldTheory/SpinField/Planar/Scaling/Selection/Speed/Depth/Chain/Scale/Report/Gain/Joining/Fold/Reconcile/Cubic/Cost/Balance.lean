module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Cost.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Cost.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the order and endpoint bound before fixing a single threshold
for all retained diagrams. The exponential loss absorbs the graph expense. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost

open Filter Finset Network Contact WordJet PowerSeries Real
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup X]
    {F : Flow.Frame κ} {b : Book κ} {l : Filter ℕ} {A : ℕ → ℝ} {T : ℕ → ℕ}
    {P : ℕ → ℕ → List Signal.Mark → X → Direction}
    {R : ℕ → F.Tone → ℝ} {K D ε H σ c D₀ : ℝ} {L : ℕ}

private theorem small (hc : 0 < c) (hσ : 0 < σ) (B : ℝ) :
    ∀ᶠ j : ℕ in atTop, (exp (-c*j) + exp (-(4*σ)*j)) * B ≤ 1 := by
  filter_upwards [close_room hc (2*B),
    close_room (by positivity : 0 < 4*σ) (2*B)] with j h₀ h₁
  linarith only [h₀,h₁]

set_option maxHeartbeats 2000000 in
theorem uniform (h : Ordinary l F b A T P R ε D K c)
    (ha : 1 < F.protect) (hb : F.protect^2 < F.ratio.val)
    (hw : ∀ t : F.Tone, (b.scheme (form t)).Bounded L H)
    (hD : D ≤ D₀) (hr : Room F b ε D₀ K c L H)
    (N k : ℕ) (hσ : 0 < σ) :
    ∃ E ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ t : F.Tone, F.size t ≤ A s → t.val.val.1 ≤ N →
      ∀ j ∈ Icc (Meet.Weight.start E (F.size t)) (T s), ∀ x, ‖x‖ ≤ 1 →
      ∀ g : Words t → Direction,
        (∀ w, Ready ε t j w → w.card ≤ Length.limit L N →
          testNorm k 1 (probe b P s j t x w - g w) ≤ exp (-(4*σ)*j)) →
        testNorm k 1 ((code b t).finish C (fill b t (probe b P s j t x)) -
          (code b t).finish C (fill b t g)) ≤ exp (-(σ/2)*j) := by
  obtain ⟨M,hM,hp⟩ := h.price k _ (fraction_pos k (half_pos hσ))
  have hk := (double h.size).trans (rate_bounds κ L H K).1
  obtain ⟨V,hV,hv⟩ := Contact.paid b.base b.inner b.outer ha hb (double (double hk))
  let f := Cut.Wall.feeAt κ L H (2*K)
  have hf : 1 ≤ f := Cut.Wall.fee_ge_one L H (double h.size)
  obtain ⟨E,hE,he⟩ := enlarge (F := F)
    ((small h.decay hσ f).and (gain_room hf hM hσ k))
    (hr.one.trans (le_max_left D₀ (V/(σ/2))))
  refine ⟨E,(hr.one.trans (le_max_left ..)).trans hE,?_⟩
  filter_upwards [hp,h.physical] with s hs ht t hA hN j hj x hx g hg
  obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
  have hstart := (Layer.later (F.size_nonneg t) ((le_max_left ..).trans hE)).trans hj₀
  have hend := (Layer.later (F.size_nonneg t) ((le_max_right ..).trans hE)).trans hj₀
  have hprior := mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) hD).trans hstart,hj₁⟩
  obtain ⟨r,_,hi⟩ := ht t hA
  obtain ⟨hsmall,hm,hu,hg'⟩ := he t j hj₀
  have hvalid := hr.valid t j hstart
  rw [← restore (hw t) hvalid ha hb hN (probe b P s j t x) g]
  exact (local_bound (hw t) h.size (exp_pos _).le hσ (hi j hprior x hx) hvalid
    (hv t) hsmall hm hu hg' (hs t hA j hprior x hx)
      (near_patch (exp_pos _).le hg)).trans (absorbed hV hσ hend)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost
end
