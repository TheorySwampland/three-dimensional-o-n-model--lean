module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Settled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complete the physical visit from the calibration estimate and the cutoff comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {Z T P N Y₁ Y₂ Z₁ Z₂ ε η C₀ C₁ K₀ K₁ δ γ : ℝ} {j b₀ : ℕ}

variable {S₀ : LatticeFamily} {p₀ : RealTest} {Y₀ : Shell ν B G}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp}

def EndPrices (ν : Construction.Mesh.Grid.Law) :=
  ∃ B₀ ≥ (1:ℝ), ∀ {B : ℝ} {g : Primitive.Control}, B₀ ≤ B →
    ∀ Y : Shell ν B g, Y.σ ≤ 1/8 → Marked Y

theorem conclude (hc : EndPrices ν) (ht : Compact s) : Stamped s := by
  obtain ⟨A,hA,B₁,_,h₁⟩ := supply hν
  obtain ⟨B₂,_,h₂⟩ := hc
  obtain ⟨B₃,h₀,h₃⟩ := cutoff ht
  refine ⟨max B₃ (max B₁ B₂),h₀.trans (le_max_left ..),?_⟩
  intro B hB
  obtain ⟨hb₃,hb⟩ := max_le_iff.mp hB
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb
  obtain ⟨η₁,hη₁,hy⟩ := h₁ B hb₁
  obtain ⟨η₃,hη₃,hx⟩ := h₃ B hb₃
  refine ⟨min η₁ η₃,by positivity,?_⟩
  intro Y₀ hh
  obtain ⟨hs,hr⟩ := le_min_iff.mp hh
  have hσ : Y₀.σ ≤ 1/8 := by linarith only [Y₀.reserve,Y₀.small.2]
  have hj := joint hA (hy Y₀ hs) (h₂ hb₂ Y₀ hσ)
  obtain ⟨ε,hε,C,hC,V,hV,h⟩ := settled hA hj (hx Y₀ hr)

  refine ⟨ε,hε,C,hC,V,hV,fun e he j => ?_⟩
  obtain ⟨O,ho,hf,h⟩ := h e he j
  refine ⟨O,ho,hf,fun p hp D hd => ?_⟩
  obtain ⟨K,hK,N,h⟩ := h p hp D hd
  refine ⟨K,hK,N,?_⟩
  intro F hF w M a q l m hn hm hw
  subst ν
  exact h F rfl w M a q l m hn hm hw

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
