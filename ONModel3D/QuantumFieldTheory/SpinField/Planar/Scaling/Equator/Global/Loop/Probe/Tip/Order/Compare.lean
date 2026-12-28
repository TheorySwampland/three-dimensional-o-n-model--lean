module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Order.Finite

/-! Use one common ordered band for two bounded moving windows.
The earlier and later contributions add up to exactly the four finite
entropy readings of the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Order

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Anchor

variable {ι : Type*} [LinearOrder ι] {S : Finset Sweep.Site → ℝ} {M : ℝ}
    {A B D K J : Set ℂ} {z : ℂ} {f : ℂ → ℝ}

def fee (o : Anchor.Order ι) (S : Finset Sweep.Site → ℝ) (A B D : Set ℂ) (z : ℂ) :=
  Repair.pressure S (o.history A B z) z + Repair.pressure S (o.reverse.history A D z) z

theorem nonneg (o : Anchor.Order ι) (he : ExteriorMonotone S) (hm : SiteBound S M)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hd : Sweep.Window D)
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D) (z : ℂ) :
    0 ≤ fee o S A B D z := by
  apply reverse he hm (o.window ha hb _) (o.reverse.window ha hd _)
  filter_upwards with a i _ hi
  rintro (h|h)
  · exact hi.elim (fun hu => disjoint_left.mp hbd hu h)
      (fun hu => disjoint_left.mp had hu.1 h)
  exact hi.elim (fun hu => disjoint_left.mp hab h.1 hu)
    (fun hu => hu.2.not_ge h.2.le)

theorem fee_integral (o : Anchor.Order ι) (hs : StripEntropy S M)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hd : Sweep.Window D)
    (hab : Disjoint A B) (had : Disjoint A D) :
    IntegrableOn (fee o S A B D) A ∧
      (∫ z in A, fee o S A B D z) = Arm.Buffer.price S A B D := by
  have h₁ := integrable o hs.site ha hb
  have h₂ := integrable o.reverse hs.site ha hd
  refine ⟨h₁.add h₂,?_⟩
  unfold fee
  rw [integral_add h₁ h₂,integral o hs.translate hs.site ha hb hab,
    integral o.reverse hs.translate hs.site ha hd had,Arm.Buffer.price]

theorem ceiling (h : Fits A B D K f z) (hs : StripEntropy S M)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hk : Sweep.Window K)
    (hf : Measurable f) (hu : Untied A f z) :
    Repair.pressure S K z ≤ Repair.pressure S ((byTime f hf).history A B z) z := by
  have hw := (byTime f hf).window ha hb z
  apply integral_mono_ae (Front.score_integrable hs.site hk z) (Front.score_integrable hs.site hw z)
  filter_upwards [hu] with a h₁
  refine hs.submod.increment_antitone (A := Repair.environment _ a z)
    (B := Repair.environment K a z) ?_ (Finset.notMem_erase _ _)
  intro i hi
  rw [Repair.mem_env hw] at hi
  rw [Repair.mem_env hk]
  refine ⟨hi.1,?_⟩
  rcases hi.2 with h₂|h₂
  · exact h.before h₂
  exact h.early _ h₂.1 ((key_lt.mp h₂.2).resolve_right
    fun hx => h₁ i hi.1 h₂.1 hx.1)

theorem floor (h : Fits A B D K f z) (he : ExteriorMonotone S) (hm : SiteBound S M)
    (ha : Sweep.Window A) (hd : Sweep.Window D) (hk : Sweep.Window K)
    (hf : Measurable f) (hu : Untied A f z) :
    -Repair.pressure S K z ≤ Repair.pressure S ((byTime f hf).reverse.history A D z) z := by
  rw [neg_le_iff_add_nonneg,add_comm]
  apply reverse he hm hk ((byTime f hf).reverse.window ha hd _)
  filter_upwards [hu] with a h₁ i hi hi'
  rintro (hj|hj)
  · exact h.after hj hi'
  exact h.late _ hj.1 ((key_lt.mp hj.2).resolve_right
    fun hx => h₁ i hi hj.1 hx.1.symm) hi'

theorem compare (h : Fits A B D K f z) (k : Fits A B D J f z)
    (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hd : Sweep.Window D)
    (hk : Sweep.Window K) (hj : Sweep.Window J) (hf : Measurable f) (hu : Untied A f z) :
    Repair.pressure S K z - Repair.pressure S J z ≤ fee (byTime f hf) S A B D z := by
  rw [sub_eq_add_neg]
  exact add_le_add (ceiling h hs ha hb hk hf hu) (floor k he hs.site ha hd hj hf hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Order
end
