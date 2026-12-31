module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Cascade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Batch

/-! Trim the inner and outer margins from a vacant interval. Only
its middle needs a menu. The remaining direct graph maps have
bounds independent of the parent width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Network.Flow Network.Flow.Slot Finset
open scoped Classical

variable {κ H U A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype A]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {m r a c M N n l L : ℕ} {Ω : Type*} {Y : Fan F m M N n u}
    {P : High.Panel h p H U} {Z : Tests Ω A (Mass F u) m} {ρ K : ℝ}
    {V : Fin n → Mass F u}

def allowance (P : High.Panel h p H U) (ρ K : ℝ) (L : ℕ) :=
  let A := fee F η ρ L
  max A (A * ((P.gain + 1) * (1+K*‖P.Q‖)) * A)

def Service (Y : Fan F m M N n u) (P : High.Panel h p H U)
    (Z : Tests Ω A (Mass F u) m) (r l : ℕ) (K : ℝ) :=
  ∀ a c, l ≤ a → a < c → c ≤ M → Margin Y.bin N (univ.erase Y.k) a c ∅ →
    Served P Z r K a c

theorem vacant (hr : Y.Reads η h.fit.one V Z) (hρ : P.a*γ = ρ)
    (h₁ : 1 ≤ ρ) (hk : 0 ≤ K) (hl : l + (N-M) + 2 ≤ L)
    (hx : Service Y P Z r l K) (hs : Span Y.bin M N a c ∅)
    (he : Margin Y.bin N (univ.erase Y.k) a c ∅) :
    Available Z r (fun j => ρ^j) a c (allowance P ρ K L) := by
  let A := fee F η ρ L
  have hA : 0 ≤ A := zero_le_one.trans (fee_one Y.b.base.le η h₁ L)
  have hB : 0 ≤ P.gain := norm_nonneg _
  have hpos : 0 ≤ ρ := zero_le_one.trans h₁
  have hM := Y.b.terminal
  have ha := hs.start
  have hc := hs.stop
  have hle := hs.mono
  by_cases hshort : c-a ≤ L
  · exact Fan.short hr h₁ (le_max_left _ _) r a c hs he hshort
  let i := max a l
  let j := min c M
  have hij : i < j := by unfold i j; omega
  have hi : i ≤ M := hij.le.trans (min_le_right _ _)
  have hj : j ≤ M := min_le_right _ _
  have hi' : a ≤ i := le_max_left _ _
  have hj' : j ≤ c := min_le_left _ _
  have h₀ := Fan.short hr h₁ (le_refl A) r a i ⟨ha,.inl hi,hi',by simp,by simp⟩
    (he.empty le_rfl (hij.le.trans hj') (by omega)) (by unfold i; omega)
  have h₂ := Fan.short hr h₁ (le_refl A) r j c ⟨.inl hj,hc,hj',by simp,by simp⟩
    (he.empty (hi'.trans hij.le) le_rfl (by omega)) (by unfold j; omega)
  have h₃ := (hx i j (le_max_right _ _) hij hj
    (he.empty hi' hj' (by omega))).available hρ hij.le
  exact ((h₀.follow h₃ (by positivity)).follow h₂ hA).mono (pow_nonneg hpos _) (le_max_right _ _)

theorem cascade (hr : Y.Reads η h.fit.one V Z) (hρ : P.a*γ = ρ)
    (h₁ : 1 ≤ ρ) (hk : 0 ≤ K) (hl : l + (N-M) + 2 ≤ L)
    (hx : Service Y P Z r l K) :
    Cascade Z r (fun j => ρ^j) (allowance P ρ K L)
      (univ.erase Y.k) Y.bin (Y.attached η V) M N where
  unit := (fee_one Y.b.base.le η h₁ L).trans (le_max_left _ _)
  weight _ := pow_nonneg (zero_le_one.trans h₁) _
  price := Y.attached_nonneg η V
  margin := Y.b.terminal.le
  bounded _ _ := Y.b.cap _
  gap _ _ := vacant hr hρ h₁ hk hl hx
  batch := Fan.batch hr h₁ (le_max_left _ _) r (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
