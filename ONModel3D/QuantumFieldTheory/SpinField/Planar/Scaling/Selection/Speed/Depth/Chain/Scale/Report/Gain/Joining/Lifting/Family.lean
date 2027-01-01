module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Uniform

/-! The opening of root detection uses the physical law only at
the center. Elsewhere both damping estimates use real positive
letter laws, their common finite coordinates and the local kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Carrier.Contact (Words Follows)

variable {ι : Type} {l : Filter ι} {q : ι → Letters A} {y : ∀ i, Base β K (q i)}
    {f : Frame x F} {g : ∀ i, Frame (y i) F}
    {u : f.Lift k α P} {v : ∀ i, (g i).Lift k α P}

open Meet.Reading.Orbit.Moment (two_le)

open Joining.Lifting.Frame

variable [FiniteDimensional ℝ F] {κ : ℝ} {N : ℕ}

theorem family (hp : Words l q p) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 < C)
    (hd : 0 < d) (he : 0 ≤ e) (hκ : 0 < κ) (hl : ∀ i, Lower (q i) κ)
    (h : f.Data k a N c C d e) (h' : ∀ i, (g i).Data k a N c C d e)
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z))
    (hs : ∀ z, Tendsto (fun i => (g i).shift.symm z) l (𝓝 (f.shift.symm z)))
    (hz : f.Detected) :
    ∃ r > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ i in l, Nonempty (Band (y i) k (a+a) r R) := by
  obtain ⟨H,hH,hE⟩ := envelope a hc
  obtain ⟨P,_,L,hL⟩ := Spectrum.cut m (a+a) hd (polynomial_pos N a hC) (half_pos hc)
  let D := max C (max (polynomial N a C) (P*reserve C H*defectCost C e))
  have h₀ : C ≤ D := le_max_left _ _
  have h₁ : polynomial N a C ≤ D := le_max_of_le_right (le_max_left _ _)
  have h₂ : P*reserve C H*defectCost C e ≤ D := le_max_of_le_right (le_max_right _ _)
  exact uniform hp hk hc (hC.trans_le h₀) (half_pos hd) he hκ hl
    (h.estimate hk hd hc hC.le hH.le hE hL h₀ h₁ h₂)
    (fun i => (h' i).estimate hk hd hc hC.le hH.le hE hL h₀ h₁ h₂) ha hs hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
