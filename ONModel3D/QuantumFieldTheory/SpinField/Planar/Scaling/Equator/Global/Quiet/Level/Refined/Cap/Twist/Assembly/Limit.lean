module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Series.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Band.Physical

/-! Projected convergence and the exact intrinsic reading for one
principal entry at the prescribed enlarged disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly

open Set Metric Filter
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Refined.Dyadic (step)
open Cap.Row (self)
open Cap.Local (response)
open Twist.Price (Actual)
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {D : VonNeumannAlgebra H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K : Submodule ℂ H} {u κ t' r i o d C : ℝ} {k N : ℕ}

open Cap.Window (ring)

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]
    {U : Motion H} {δ R e : ℝ} {F : ℕ → H → ℝ} {W : ℕ → H}

local notation "B" => M (ball 0 R)
local notation "I" => M (ball 0 i)
local notation "E" => ball (0:ℂ) r
local notation "T" => ring 0 i o
local notation "O" => M (ball 0 o)

theorem limit (m : Mesh.Input M Ω) (f : Reservoir.Charts M Ω U K e)
    (w : Pair M κ 0 r δ i o) (hR : o < R) (ht : 0 < t') (ha : Select.Aligned κ t' E)
    (h : Cyclic B Ω) (v : Cyclic (B).commutant Ω)
    (hw : ∀ᶠ n in atTop, Actual h v (F n) (W n) ∧
      Series.Sample h v M κ (step t' n) E T I (M E) O (W n)) :
    ∃ z, Principal M Ω K κ t' r i o h v F W z := by
  have hr := w.target.positive
  have hn := (Band.concentric 0 w.cuts.pos (w.cuts.lower.trans w.cuts.upper)).available
  have hk := Nest.reduces f 0 (hr.trans (w.cuts.upper.trans hR)) h v
  obtain ⟨z,hz,hh⟩ := Series.main m f (f.motion _) hk (Window.inner_room m.net i 0 hR)
    hn w.target.ratio ht ha (Transverse.Circles.ball 0 hr) (hw.mono fun _ h => h.2)
  refine ⟨z,ha,hw.mono (fun _ h => h.1),hz,hh,?_⟩
  filter_upwards [hw] with n hn x y hx hp
  obtain ⟨ι,h₁,h₂,D,d,g⟩ := hn.2
  obtain ⟨a,he⟩ := d.measure hx hp
  exact ⟨ι,h₁,h₂,D,a,he,g.read x y hp hx a he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
