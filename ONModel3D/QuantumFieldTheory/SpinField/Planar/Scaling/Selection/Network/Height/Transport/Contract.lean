module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Bound
import Mathlib.Tactic.FieldSimp

/-! At a distance greater than two in physical units, the error
is bounded by the same power of the relative wall distance for
every lattice measurement on this grid. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Thermal.Dose.Transport.Physical (Stage Heated Geometric unitRadial radial
  fiber value value_onto value_injective value_smul value_norm value_real value_add
  value_heat value_magnetic value_lift)
open Thermal.Dose.Transport.Physical.Invariant (Model stabilizer_rigid)
open Equator.Peak.Wall.Width (output output_le)
open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped InnerProductSpace

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {Ω : H} {P : Set H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {m : H →L[ℂ] H} {j : E →ₗᵢ[ℂ] H} {s q : ℝ}
    (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m)
    (B : Model M D Ω J (unitRadial J l p) m j)
    (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

open Filter Stress.Fixed
open Thermal.Dose.Transport.Physical (motion)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Detection.Mixing (Priced factor factor_pos)
open Thermal.Exclusion.Delete.Exterior (System)
open Equator.Peak.Wall.Width (Evolution Reading strong_factor output_propagate)
open scoped Topology

variable {U : Ultrafilter ℕ} {N r : ℕ → ℕ} {X : ℕ → Observable}
    {A Z b u : ℝ} {k : ℕ} {T : Frame (fiber h I hI) (U : Filter ℕ)}

include g B in
theorem contract (hq : ∀ d ∈ (F).bottoms, q ≤ d) (hq' : 0 ≤ q)
    (he : Evolution T (motion S h I hI) N V J l p)
    (hs : System T (motion S h I hI) N k A) (ht : Current.BoundedTwist)
    (hn : Tendsto N U atTop) (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) U (𝓝 b))
    (hz : 0 < Z) (hx : Priced ↑U r X Z) (hk : factor k*b ≤ 2) (hu : 2/b < u) :
    ∃ x : H, Reading T N V X (u*b) x ∧
      ∃ z : E, ‖x - j z‖ ≤ A*Z*(2/b/u)^q := by
  obtain ⟨w,hw,hread⟩ := strong_factor hs ht hn hb hr hz hx
  have ha := mul_pos (factor_pos k) hb
  have h₀ : b < factor k*b := lt_mul_of_one_lt_left hb
    (lt_trans (by norm_num : (1:ℝ) < 8) hs.separated)
  have hub := (div_lt_iff₀ hb).mp hu
  have hut := hk.trans hub.le
  have hpos := ha.trans_le hut
  have hbase : Reading T N V X (factor k*b) (output J l p (factor k*b) (V w)) :=
    ⟨_,he.terminal _ _,hread⟩
  have hlate := hbase.later he hn hr hx h₀ ha hut
  rw [output_propagate he.heats ha hut] at hlate
  have hd : factor k*b/(u*b) ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨div_pos ha hpos,div_le_one_of_le₀ hut hpos.le⟩
  obtain ⟨z,hz'⟩ := output_decay S g h B I hI hq hd w (u*b)
  refine ⟨_,hlate,z,hz'.trans ?_⟩
  rw [mul_comm (A*Z)]
  have hu' := (div_pos two_pos hb).trans hu
  have hratio : factor k*b/(u*b) ≤ 2/b/u :=
    (div_le_div_of_nonneg_right hk hpos.le).trans_eq (by field_simp)
  exact mul_le_mul (Real.rpow_le_rpow hd.1.le hratio hq') hw
    (norm_nonneg _) (Real.rpow_nonneg (div_pos (div_pos two_pos hb) hu').le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
