module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Projection

/-! Bounds on the lower endpoint of the nonvacuum singlet spectrum.
Restricting the endpoint to spin zero gives the same bounds. No
eigenvector or prior identification of the lowest energy is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.CFT
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : ConformalAction 2 V}

namespace Bands

variable (W : Bands A)

/-- The cutoffs meeting a nonvacuum singlet of one of the chosen spins. -/
def cuts (L : Set ℕ) : Set ℝ := {b | ∃ l ∈ L, W.space .singlet l b ≠ ⊥}

def first (L : Set ℕ) : ℝ := sInf (W.cuts L)

/-- A positive open scalar band already meets a smaller rational cutoff. -/
theorem below {ν : Spectrum} (h : W.Carries ν) {b : ℝ}
    (hm : 0 < ν .singlet {x | x.2 = 0 ∧ x.1 < b}) :
    ∃ q : ℚ, (q:ℝ) < b ∧ W.space .singlet 0 q ≠ ⊥ := by
  by_contra! hn
  have he (q : ℚ) : ∀ᵐ x ∂ν .singlet, (q:ℝ) < b → ¬ (x.2 = 0 ∧ x.1 < (q:ℝ)) := by
    by_cases hq : (q:ℝ) < b
    · simpa only [ae_iff, hq, true_implies, not_not] using
        h .singlet 0 q (hn q hq)
    · exact Eventually.of_forall fun _ h' => (hq h').elim
  have hz : ∀ᵐ x ∂ν .singlet, ¬ (x.2 = 0 ∧ x.1 < b) := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    rintro ⟨hs,hb⟩
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hb
    exact hx q h₂ ⟨hs,h₁⟩
  exact hm.ne' (by simpa only [ae_iff, not_not] using hz)

end Bands

namespace Projection

variable {W : Bands A} {μ τ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2} {K : Kernel 2}
    {ν : Spectrum} (P : Projection W H μ Δ)

include P in
theorem lower (h : Word.Estimates μ) (hs : Scales μ Δ) (hl : 0 ≤ Δ) (L : Set ℕ) :
    2 * Δ ∈ lowerBounds (W.cuts L) := by
  rintro b ⟨l,_,hne⟩
  exact (lt_of_not_ge fun he => hne (P.empty h hs hl _ _ he)).le

/-- The same low scalar band gives the upper bound for every
spin restriction containing zero. -/
theorem interval (h : Word.Estimates μ) (hs : Scales μ Δ) (ha : Relations A)
    (hd : P.Dipoles ν) (hr : Resolution (K 4) Δ ν)
    (hm : RepresentsMoments τ M) (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) {L : Set ℕ} (hL : 0 ∈ L) :
    (W.cuts L).Nonempty ∧ 2 * Δ ≤ W.first L ∧ W.first L + 1/1000 < min (4 * Δ) (11/4) := by
  have hw := P.carries hd
  have hsp := W.supported ha (P.scalar h hs hl) hw hr hm hk
  obtain ⟨i,hi,hcut⟩ := select hl hu
  have hcross := ((hr.expansion.of_moments hm hk hc).plane.reflects hsp.damp
    hr.expansion.converges.room).crosses hsp.damp hr.expansion.converges.room
  have hband := hcross.margin_band hsp.damp i hl.le hi
  have hv : 0 < ν .singlet {x | x.2 = 0 ∧ x.1 < Margin.limit i} :=
    pos_iff_ne_zero.mpr fun hz => hband.ne' (Spectrum.damp_ac ν .singlet hz)
  obtain ⟨q,hq,hq'⟩ := W.below hw hv
  have hmem : (q:ℝ) ∈ W.cuts L := ⟨0,hL,hq'⟩
  have hb := P.lower h hs (by linarith) L
  refine ⟨⟨_,hmem⟩,le_csInf ⟨_,hmem⟩ hb, ?_⟩
  have hq₀ : W.first L ≤ (q:ℝ) := csInf_le ⟨_,hb⟩ hmem
  unfold Margin.limit at hq
  linarith only [hq₀, hq, hcut]

/-- A single variance-normalized lattice subsequence supplies every
word estimate on the magnetic space. The component normalization of
the separated kernel can differ by a fixed positive multiplier. -/
theorem lattice_interval {ρ : Collision.State} {S : LatticeFamily} {c : Spacing}
    (hρ : IsFreeBoundaryState NonGaussian.betaChi ρ) (hS : IsRawField S)
    {hg : ∀ x, 0 ≤ spinTwoPoint ρ x} {a : ℕ → Spacing} (ha : Vanishing a)
    (hlaw : HasFieldLimit atTop (fun i => law ρ S (varianceUnit ρ hg) (a i)) μ)
    (hs : Scales μ Δ) (hA : Relations A) (hd : P.Dipoles ν) (hr : Resolution (K 4) Δ ν)
    (hm : RepresentsMoments (μ.map (fun ω => c.val • ω)) M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) :
    2 * Δ ≤ W.first Set.univ ∧ W.first Set.univ ≤ W.first {0} ∧
      W.first {0} + 1/1000 < min (4 * Δ) (11/4) := by
  have he := Word.Estimates.of_lattice hρ hS ha hlaw
  have h₁ := P.interval he hs hA hd hr hm hk hc hl hu (Set.mem_univ 0)
  have h₂ := P.interval he hs hA hd hr hm hk hc hl hu (Set.mem_singleton 0)
  have hlo : BddBelow (W.cuts Set.univ) := ⟨_,P.lower he hs (by linarith) _⟩
  refine ⟨h₁.2.1, csInf_le_csInf hlo h₂.1 ?_, h₂.2.2⟩
  rintro b ⟨l,_,hb⟩
  exact ⟨l,Set.mem_univ _,hb⟩

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity
