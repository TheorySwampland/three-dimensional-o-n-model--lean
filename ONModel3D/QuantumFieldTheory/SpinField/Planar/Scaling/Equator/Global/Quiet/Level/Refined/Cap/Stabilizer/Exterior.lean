module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Dual
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Exterior exactness in a circular frame implies absolute duality, hence exterior exactness in any other circular frame containing the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open Refined.Cell (ExteriorExact)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H} {U : Motion H}
    {E A : Set ℂ} {p w : ℂ} {r b s : ℝ} {φ : ℂ → ℂ}

theorem transport (h : ExteriorExact M A E)
    (he : φ '' (A \ closure E) = φ '' A \ closure (φ '' E))
    (ha : M (φ '' A) = conjugate U (M A)) (hd : M (φ '' E) = conjugate U (M E))
    (hg : M (φ '' (A \ closure E)) = conjugate U (M (A \ closure E))) :
    ExteriorExact M (φ '' A) (φ '' E) := by
  rw [ExteriorExact,← he,ha,hd,hg,conjugate_commutant,conjugate_commutant,h,conjugate_join]

local notation "P" => planeNet G.net

theorem absolute (m : Seamless P) (hc : Corner.Circles G) (hr : 0 < r)
    (hi : E ⊆ ball p r) (h : ExteriorExact P (ball p r) E) :
    (P (closure E)ᶜ).commutant = P E := by
  have hd : (P (closure (ball p r))ᶜ).commutant = P (ball p r) :=
    Read.Price.dual_disk m hc p hr
  have he : (P E).commutant = P (closure E)ᶜ := by
    apply le_antisymm _ (m.planar.locality (disjoint_compl_left.mono_right subset_closure))
    rw [h,← hd,VonNeumannAlgebra.commutant_commutant]
    exact join_le.mpr ⟨m.planar.isotone (compl_subset_compl.mpr (closure_mono hi)),
      m.planar.isotone (fun _ hz => hz.2)⟩
  rw [← he,VonNeumannAlgebra.commutant_commutant]

theorem place (hs : 0 < s) :
    ExteriorExact (placed M s) A E ↔ ExteriorExact M (s • A) (s • E) := by
  change (M (s • E)).commutant = join (M (s • A)).commutant (M (s • (A \ closure E))) ↔ _
  rw [ExteriorExact,closure_smul₀' hs.ne',smul_set_sdiff₀ hs.ne']

theorem reframe (m : Seamless P) (hc : Corner.Circles G) (hs : 0 < s) (hr : 0 < r)
    (hb : 0 < b) (hi : E ⊆ ball p r) (hj : E ⊆ ball w b)
    (h : ExteriorExact (placed P s) (ball p r) E) :
    ExteriorExact (placed P s) (ball w b) E := by
  have h₁ : s • E ⊆ s • ball p r := (smul_set_subset_smul_set_iff₀ hs.ne').mpr hi
  have h₂ : s • E ⊆ s • ball w b := (smul_set_subset_smul_set_iff₀ hs.ne').mpr hj
  rw [place hs,smul_ball hs.ne',Real.norm_of_nonneg hs.le] at h ⊢
  rw [smul_ball hs.ne',Real.norm_of_nonneg hs.le] at h₁ h₂
  exact Cell.exterior_exact m isOpen_ball (Cell.disk m _ (mul_pos hs hb)) h₂
    (absolute m hc (mul_pos hs hr) h₁ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
