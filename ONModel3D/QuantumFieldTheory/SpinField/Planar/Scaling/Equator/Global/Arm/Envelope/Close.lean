module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Barrier

/-! Close an estimate that uses a fraction of the largest finite arm
reading seen so far. Finiteness on bounded scales follows from the area
of the newly swept rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Envelope

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse
open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {b C r R : ℝ}

def Within (S : Finset Sweep.Site → ℝ) (R B : ℝ) : Prop :=
  ∀ r ∈ Ioc 0 R, excess S r (8*r) ≤ B

theorem initial (hs : StripEntropy S b) (R : ℝ) : Within S R (16*b*R^2) := by
  intro r hr
  have hu : 0 ≤ 8*r := by linarith only [hr.1]
  have ht := cost_increment_bound hs.site hr.1.le le_rfl hu
  rw [zero_add,cost_zero] at ht
  have hb : 0 ≤ b := (abs_nonneg _).trans (hs.site 0 ∅)
  rw [excess]
  linarith only [(abs_le.mp ht).2,mul_nonneg hu (lineRate_nonneg hs.nonneg r),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 2) hb]

theorem close (hs : StripEntropy S b)
    (h : ∀ᶠ r in atTop, ∀ B, 0 ≤ B → Within S r B → excess S r (8*r) ≤ C + B/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r > 0, excess S r (8*r) ≤ A := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  let A := max (16*b*R^2) (2*C)
  have hb : 0 ≤ b := (abs_nonneg _).trans (hs.site 0 ∅)
  have hA : 0 ≤ A := le_max_of_le_left (by positivity)
  refine ⟨A,hA,?_⟩
  intro r hr
  let K := (fun u => excess S u (8*u)) '' Ioc 0 r
  have hn : excess S r (8*r) ∈ K := mem_image_of_mem _ ⟨hr,le_rfl⟩
  have hbd : BddAbove K := by
    refine ⟨16*b*r^2,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact initial hs _ _ hu
  have h₀ := (excess_nonneg hs.submod hs.translate hs.nonneg r (show 0 ≤ 8*r by positivity)).trans
    (le_csSup hbd hn)
  apply (le_csSup hbd hn).trans
  have hsup : sSup K ≤ max A (C + sSup K/2) := by
    apply csSup_le ⟨_,hn⟩
    rintro _ ⟨u,hu,rfl⟩
    rcases le_total u R with hsmall | hbig
    · exact le_max_of_le_left ((initial hs _ _ ⟨hu.1,hsmall⟩).trans (le_max_left ..))
    apply le_max_of_le_right (hR u hbig _ h₀ ?_)
    intro v hv
    exact le_csSup hbd (mem_image_of_mem _ ⟨hv.1,hv.2.trans hu.2⟩)
  exact (le_max_iff.mp hsup).elim id fun he => le_max_of_le_right (by linarith only [he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Envelope
end
