module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Expansion

/-! The private grid and the compensation radius give a summable error for the integrated column on each window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Flow.Slot (scale Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local.Point (pointMap pointMap_apply)
open Recovery.Local.Grid (selected point)
open Mark.Book (Remote)

variable {η : Wide} {γ : ℝ} {j : ℕ} {r : Room F q η γ}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    {V I : Values n (Mass F q)}
    {A : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q)}
    {h₀ : 0 ≤ q} {h : Window F q u k S a}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (o : F.Tables) {x : (ι → ℝ) → Table.Map F.Tone}

theorem synchronized (p L d : ℕ) (hb : F.ratio.val^p = b)
    (ha : a.val * (scale F j).val = (b^L)⁻¹) :
    (b^(d+L))⁻¹ = a.val * (scale F (j+p*d)).val := by
  rw [scale_add,mul_comm (scale F (p*d)).val,← mul_assoc,ha,Flow.Slot.scale_val,pow_mul,
    hb,pow_add,mul_inv_rev]

def gridValue (r : Room F q η γ) (I : Values n (Mass F q))
    (h : Window F q u k S a) (W : Fin k → Values n (Mass F q))
    (b : ℝ) (p L d : ℕ) (i : Site) :=
  onRegion (fun y => pointMap h η r.fit.one r.upper W y (shrinkJet r (p*(d-L)) I))
    (point ((b^d)⁻¹) i)

theorem gridValue_apply (r : Room F q η γ) (I : Values n (Mass F q))
    (h : Window F q u k S a) (W : Fin k → Values n (Mass F q))
    (b : ℝ) (p L d : ℕ) (i : Site) (y : S) (hy : y.val = point ((b^(d+L))⁻¹) i) :
    gridValue r I h W b p L (d+L) i =
      pointMap h η r.fit.one r.upper W y (shrinkJet r (p*d) I) := by
  rw [gridValue,Nat.add_sub_cancel,← hy,onRegion_apply _ _ y.property]

theorem sample_window (hx : AnalyticAt ℝ x 0)
    (hr : Initial.Place.Invariant F (Full.printed ψ η o x))
    (hu : u < 1/2) (W : Fin k → Values n (Mass F q))
    (hs : Local.Grid.Regular S) (hc : Clearance h) (hp : ∃ p : ℤ, a.val = F.period^p)
    (p L : ℕ) (hb : 1 < b) (hh : F.ratio.val^p = b)
    (ha : a.val * (scale F j).val = (b^L)⁻¹)
    (hj : (scale F j).val * (1+q) ≤ q)
    {C β : ℝ} (hg : 0 < β) (hβ : b^3 < β^p) (hA : ∀ l, ‖A l‖ ≤ C * (β⁻¹)^l)
    (e : Expansion r h₀ (exteriorRead hn ψ r.fit.one r.upper η o x) A j V I) :
    Small (kernel (exteriorRead hn ψ r.fit.one hu η o x))
      (fun d => (∑ i ∈ selected ((b^d)⁻¹) S, gridValue r I h W b p L d i) -
        h.column η r.fit.one r.upper V W) := by
  obtain ⟨D,hD,hb'⟩ := Local.Point.uniform h η r.fit.one r.upper W
  have hc₁ : 0 ≤ 2 * (ceiling F η j * ‖V‖) :=
    mul_nonneg (by norm_num) (mul_nonneg (ceiling_nonneg j) (norm_nonneg _))
  have pc := Full.chart hn ψ r.fit.one r.upper η o hx
  have gc := Full.chart hn ψ r.fit.one hu η o hx
  rw [← listen_kernel]
  refine place_grid _ hs hb hg hβ hA L _ _ _ _ hD hb' hc₁ (norm_nonneg I)
    (density_bound r.fit.one η h r.upper V W hb') ?_ ?_
    (volume_read hn ψ r.fit.one hu η o h r.upper V W hx)
  · intro d y z hd
    rw [synchronized p L d hh ha] at hd ⊢
    exact oscillation_error e hc pc gc hr W (p*d) hp hj y z hd
  intro d i y hy
  refine ⟨I,le_rfl,fun l => ?_⟩
  rw [gridValue_apply r I h W b p L d i y hy,synchronized p L d hh ha]
  exact packed_error e hc pc gc hr W (p*d) y l


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
