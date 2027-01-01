module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Room

/-! The ordinary expansion controls the constant term of the formal
inverse at any retained graph. This check uses the base realization
only, independently of the realization of the displaced target. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Meet Network Network.Diagram Real Finset
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Margin)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {ε C K c H : ℝ} {a A : ℕ → ℝ} {N : ℕ → ℕ} {L : ℕ} {l : Filter ℕ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℕ → ℕ → List Signal.Mark → X → WordJet.Direction}
    {y : ℕ → X} {R : ℕ → F.Tone → ℝ}

def Preview (b : Book κ) (t : F.Tone) (ε : ℝ) (j : ℕ) (f : Words t → WordJet.Direction) : Prop :=
  Valid b t ε j ∧ ∀ i, ∀ n < (form t).2.2 i + 1,
    (wall b t i n).Checks (Ready ε t j) → (wall b t i n).Stable f

omit [NormedSpace ℝ X] in
theorem Ordinary.preview (h : Ordinary l F b A N p R ε C K c)
    (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hr : Weight.Room l a A N)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer)
    (hb : ∀ t : F.Tone, (b.scheme (form t)).Bounded L H) (B : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ q : Label F.size a B in comap Label.time l,
      Preview b q.tone ε (depth a D q.time) (probe b p q.time (depth a D q.time) q.tone (y q.time)) := by
  obtain ⟨E,hE,he⟩ := h.room hA hB hm L H
  filter_upwards [Weight.valid he.one ha B] with D hd
  have hx := (hy.and (ha.zero.eventually_le_const zero_lt_one)).mono fun _ h => h.1.trans h.2
  have hh := h.physical.and ((hr.graphs B).and (hd.and ((hr.interior D).and hx)))
  filter_upwards [tendsto_comap.eventually hh] with q hq
  obtain ⟨hs,hu,hl,hn,hx⟩ := hq
  obtain ⟨r,_,hi⟩ := hs q.tone (q.active.trans hu)
  have hv := hl _ q.active
  have hj := mem_Icc.mpr ⟨(Layer.later (F.size_nonneg q.tone) hE).trans hv,hn⟩
  refine ⟨he.valid _ _ hv,fun i n hn hw => ?_⟩
  exact ((hi _ hj _ hx).stable (hb _) h.size (exp_pos _).le (he.small _ _ hv) hn hw).1

theorem gate_small (ha : PositiveScale l a) (hc : 0 < c) (H M : ℝ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, exp (H * window a s - c * depth a D s) * M ≤ 1 := by
  filter_upwards [ha.gain hc H 1] with D hd
  have ht := (hd.trans_tendsto (by simpa only [pow_one] using ha.zero)).mul_const M
  rw [zero_mul] at ht
  exact ht.eventually_le_const zero_lt_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
