module

public import UniqueCFT.Geometry.Pulse.CapWindow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Reflection
import UniqueCFT.Conformal.WordVacuum
import UniqueCFT.Entropy.Pulse.Charge

/-! Duality for the horizontal cut splits a hemisphere display
into two enlargements to entire half planes. The upper one has
the observation removed from both ends of the interval. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Loop.Time
open Strong.Opening (frameCharge separate_frame)
open Refined.Cell (Seam)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.Pulse (planeNet planeNet_above_zero)
open UniqueCFT.Geometry.Pulse (above open_above)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {F Y : Set ℂ}

local notation "𝓜" => planeNet G.net

theorem opposite_plane (q : Lower.Source G τ V) :
    (𝓜 bottom).commutant = 𝓜 (above 0) := by
  have he : conj ⁻¹' above 0 = bottom := by
    ext z
    simp only [mem_preimage,above,bottom,mem_ofPred_eq,Complex.conj_im,neg_pos]
  have hm : (mirror G.base).image (G.net.cut 0) = (G.net.cut 0).commutant :=
    conjugation_image G.base.1 G.base.2
  have hv := Corner.Thin.reflected_window q.motion (open_above 0)
  rw [he,planeNet_above_zero,hm] at hv
  rw [← hv,VonNeumannAlgebra.commutant_commutant,planeNet_above_zero]

theorem opposite_disjoint : Disjoint bottom (above 0) :=
  disjoint_left.mpr fun _ h h' => (show _ < (0:ℝ) from h).not_ge (le_of_lt h')

theorem split [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V) (v : Vacuum x)
    (ht : (spatialGain G.vacuum).test (𝓜 Y))
    (hf : IsOpen F) (hs : Seam 𝓜 (frontier F)) (hy : IsOpen Y) (hr : Seam 𝓜 (frontier Y))
    (hi : Y ⊆ F) (hu : Y ⊆ above 0) :
    frameCharge x 𝓜 bottom F Y ≤
      chargeAt x (𝓜 (bottom ∩ F)) (𝓜 bottom) (𝓜 Y) +
      chargeAt x (𝓜 ((above 0 \ closure Y) ∩ F)) (𝓜 (above 0 \ closure Y)) (𝓜 Y) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hd := opposite_disjoint
  have hy' := q.planar.locality (hd.mono_right hu)
  have he : Apart (𝓜 F).commutant (𝓜 Y) := anti (q.planar.isotone hi)
  have hU := q.planar.locality (show Disjoint (above 0 \ closure Y) Y from
    disjoint_left.mpr fun _ h h' => h.2 (subset_closure h'))
  have hl := q.planar.isotone (show bottom ∩ F ⊆ bottom from inter_subset_left)
  have h₁ := hy'.mono hl le_rfl
  have h₂ := h₁.join_left he
  have h₃ := q.planar.locality (hd.mono inter_subset_left
    (show (above 0 \ closure Y) ∩ F ⊆ above 0 from inter_subset_left.trans sdiff_subset) :
      Disjoint (bottom ∩ F) ((above 0 \ closure Y) ∩ F))
  have h₄ : Apart (𝓜 F).commutant (𝓜 ((above 0 \ closure Y) ∩ F)) :=
    anti (q.planar.isotone inter_subset_right)
  have hh := Pivot.split v (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) ht hl
    le_rfl (separate_frame m bottom_open hf hs) h₂ hU
    (q.planar.isotone inter_subset_left)
    ((opposite_plane q).le.trans (Pivot.split_edge m (open_above 0) hy hr))
    ((h₃.join_left h₄).join_right h₂)
  rwa [chargeAt_self,add_zero] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
