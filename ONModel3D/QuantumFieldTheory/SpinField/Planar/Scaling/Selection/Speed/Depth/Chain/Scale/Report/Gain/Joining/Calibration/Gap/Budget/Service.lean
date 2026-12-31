module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Vacant

/-! Bound the price of each individual edit and the spectral gain in
the same realization of the sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget

open Network.Flow Network.Flow.Slot Finset
open scoped Classical

variable {κ H U A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype A]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {m r a c M N n l L : ℕ} {Ω : Type*} {Y : Fan F m M N n u}
    {P : High.Panel h p H U} {Z : Tests Ω A (Mass F u) m} {ρ K B : ℝ}
    {V : Fin n → Mass F u}

def Ready (P : High.Panel h p H U) (Y : Fan F m M N n u)
    (Z : Tests Ω A (Mass F u) m) (r l : ℕ) (ρ K B : ℝ) :=
  ∀ a c, l ≤ a → a < c → c ≤ M → Margin Y.bin N (univ.erase Y.k) a c ∅ →
    Bounded Z r ρ B a c ((P.gain+1)*(1+K*‖P.Q‖))

theorem vacant (hr : Y.Reads η h.fit.one V Z) (_hρ : P.a*γ = ρ)
    (h₁ : 1 ≤ ρ) (hk : 0 ≤ K) (hl : l + (N-M) + 2 ≤ L)
    (hB₁ : 1 ≤ B) (hA₀ : fee F η ρ L ≤ B) (hx : Ready P Y Z r l ρ K B) (hs : Span Y.bin M N a c ∅)
    (he : Margin Y.bin N (univ.erase Y.k) a c ∅) :
    Bounded Z r ρ B a c (allowance P ρ K L) := by
  let A := fee F η ρ L
  have hA : 0 ≤ A := zero_le_one.trans (fee_one Y.b.base.le η h₁ L)
  have hB : 0 ≤ P.gain := norm_nonneg _
  have hpos : 0 ≤ ρ := zero_le_one.trans h₁
  have hM := Y.b.terminal
  have ha := hs.start
  have hc := hs.stop
  have hle := hs.mono
  by_cases hshort : c-a ≤ L
  · exact (short hB₁ hr h₁ (le_refl A) r a c hs he hshort hA₀).mono h₁ (le_max_left _ _)
  let i := max a l
  let j := min c M
  have hij : i < j := by unfold i j; omega
  have hi : i ≤ M := hij.le.trans (min_le_right _ _)
  have hj : j ≤ M := min_le_right _ _
  have hi' : a ≤ i := le_max_left _ _
  have hj' : j ≤ c := min_le_left _ _
  have h₀ := short hB₁ hr h₁ (le_refl A) r a i ⟨ha,.inl hi,hi',by simp,by simp⟩
    (he.empty le_rfl (hij.le.trans hj') (by omega)) (by unfold i; omega) hA₀
  have h₂ := short hB₁ hr h₁ (le_refl A) r j c ⟨.inl hj,hc,hj',by simp,by simp⟩
    (he.empty (hi'.trans hij.le) le_rfl (by omega)) (by unfold j; omega) hA₀
  have h₃ := hx i j (le_max_right _ _) hij hj
    (he.empty hi' hj' (by omega))
  exact ((h₀.follow h₃ hB₁ hi' hij.le (by positivity)).follow h₂ hB₁ (hi'.trans hij.le) hj' hA).mono h₁ (le_max_right _ _)

theorem ledger (hr : Y.Reads η h.fit.one V Z) (hρ : P.a*γ = ρ)
    (h₁ : 1 ≤ ρ) (hk : 0 ≤ K) (hl : l + (N-M) + 2 ≤ L)
    (hB₁ : 1 ≤ B) (hA₀ : fee F η ρ L ≤ B) (hx : Ready P Y Z r l ρ K B)
    (hb : ∀ s : Finset (Fin n),
      (allowance P ρ K L)^s.card * ∏ i ∈ s, Y.attached η V i ≤ B) :
    Ledger Z r ρ B (allowance P ρ K L)
      (univ.erase Y.k) Y.bin (Y.attached η V) M N where
  unit := (fee_one Y.b.base.le η h₁ L).trans (le_max_left _ _)
  base := h₁
  limit := hB₁
  price := Y.attached_nonneg η V
  margin := Y.b.terminal.le
  bounded _ _ := Y.b.cap _
  gap _ _ := vacant hr hρ h₁ hk hl hB₁ hA₀ hx
  batch a c s hn hs he hc := batch hB₁ hr h₁ (le_max_left _ _) r (by omega) a c s hn hs he hc (hb s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget
end
