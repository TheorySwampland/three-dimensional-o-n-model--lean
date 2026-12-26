module

public import ONModel3D.StatisticalMechanics.Cylinder.Assembly.Periodic
public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Assembly
public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Band.Limit

/-! Reduce the spectrum to the pressure window and the selected finite-dimensional laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly

open Filter Stiffness
open Excess (lower upper)
open scoped Topology

variable {N : ℕ+} {β ρ A m : ℝ}

/-- Two high-field cube differences and the shape window at each fixed aspect ratio. -/
def Temperature (N : ℕ+) (β ρ m : ℝ) : Prop :=
  ∀ r : ℕ, ∀ [NeZero r], ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧
    Shape.Window N β ρ m r (lower δ) (upper δ) ∧
    Excess.High N β ρ m (fun L => upper δ L / 4) ∧
    Excess.High N β ρ m (fun L => upper δ L / 2)

/-- Joint fixed-frequency limits in a vanishing orienting field. -/
def Oriented (N : ℕ+) (β ρ m A : ℝ) : Prop :=
  ∀ r R M : ℕ, ∀ [NeZero M], 0 < r → r ≤ R → r+R = 2*M →
    ∃ t, (∀ᶠ L in Shape.widths, 0 < t L) ∧ Shape.SmallEndpoint N β ρ m M t ∧
      Gauge.Tilted N β ρ m A r R M t

theorem Temperature.relative (h : Temperature N β ρ m) (hρ : 0 < ρ) (hm : 0 < m) :
    Shape.Relative N β ρ := by
  apply Shape.Relative.of_window hρ hm
  intro r _
  obtain ⟨δ,_,_,hw,_⟩ := h r
  exact ⟨_,_,hw⟩

theorem Temperature.bands (h : Temperature N β ρ m)
    (hβ : 0 ≤ β) (hρ : 0 < ρ) (hm : 0 < m) : Increment.Bands N β := by
  obtain ⟨δ,hδ,hd,hw,hu,hv⟩ := h 1
  obtain ⟨K,hK⟩ := (h.relative hρ hm).theta_le hβ hρ
  exact Band.of_limits hβ ⟨K,hK 1 one_pos⟩
    (Excess.input hβ hρ hm hδ hd hw.unit hu hv).2

theorem Oriented.lowModes (h : Oriented N β ρ m A) (hN : 2 ≤ N.val)
    (hβ : 0 ≤ β) (hρ : 0 < ρ) (hm : 0 < m) : Mixture.LowModes N β ρ A := by
  intro r R M _ hr hrR hM
  obtain ⟨t,ht,hs,hl⟩ := h r R M hr hrR hM
  exact hl.finiteLaw hN hβ hρ hm ht hs hr (hr.trans_le hrR) hM

theorem window (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (h : ResponseLaw N β ρ A)
    (ht : Temperature N β ρ (spontaneousMagnetization N β))
    (ho : Oriented N β ρ (spontaneousMagnetization N β) A) :
    IsBulkStiffness N β ρ ∧ HasOscillatorSpectrum N β ρ (fun L => Vacuum.lead N L β) := by
  have hρ := h.onset.mpr hm
  have hp := ht.relative hρ hm
  have hu := Typical.shape hN hβ
  exact ⟨Bulk.measured hN h hm, of_relative hN hβ hρ hm hp hu
    (Increment.bound hN hβ hm h (ht.bands hβ.le hρ hm))
    (fun _ hr => Typical.bulk hN hβ hm hr)
    ((ho.lowModes hN hβ.le hρ hm).readings hβ.le hρ (hp.asymptotic hβ hρ hm hu))⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly
end
