module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Realize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio

/-! Joint reflection charts on a variable-temperature sequence.
Compare its box unit with the measured unit on one subsequence,
and transport all words and the window estimate by the same scalar. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (probes probes_bump moment_product radius_tendsto chart_injective)
open Length (Band in_band)
open Reheat (Realization componentKernel)

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}

theorem moving_chart (h : Realization S b a z P) (hS : IsRawField S) {s : ℝ} (hs : 0 < s) :
    Chart (Equator.Magnetic.kernel (P.map (fun ω => s • ω))) ∧
    ∃ C : ℝ, 0 < C ∧ WindowEstimate (P.map (fun ω => s • ω)) 0 C := by
  obtain ⟨k,r,hk,hr,_,hl⟩ := h.boxRatio hS
  obtain ⟨M,hm,hj⟩ := Reheat.Reconstruction.exists_joint (b := b ∘ k) (h.fine.subseq hk) hl
  obtain ⟨_,h₀⟩ := hj.exists_separatedDensity
  have ht := hj.mirrors
  have hc := Reheat.Reconstruction.charge (b := b ∘ k) (u := a ∘ k) hl
  have hw := Reheat.Reconstruction.windowEstimate (b := b ∘ k) (h.fine.subseq hk) hl
  obtain ⟨T,hd⟩ := h₀.exists_chart hm ht (hc.separated hw)
  have he : P.map (fun ω => s • ω) =
      (P.map (fun ω => r • ω)).map (fun ω => (s/r) • ω) := by
    rw [map_smul_map_smul,div_mul_cancel₀ _ hr.ne']
  have hC := gridDecayConstant_pos
  refine ⟨⟨M,T,s/r,div_pos hs hr,ht,hd,?_⟩,⟨(s/r)^2*gridDecayConstant,by positivity,?_⟩⟩
  · intro n l X hX
    have hlim := hd.product_limit l hX (probes X) _ radius_tendsto
      (Eventually.of_forall (probes_bump X))
    have hv := ((Complex.continuous_re.tendsto _).comp hlim).const_mul ((s/r) ^ n)
    simp only [Complex.ofReal_re] at hv
    simp only [Equator.Magnetic.kernel, ite_eq_left (chart_injective hX)]
    apply Tendsto.limUnder_eq
    refine hv.congr fun j => ?_
    simp only [Function.comp_apply,FirstZero.Ball.RealWord,he,mixedMoment_map_smul]
    erw [moment_product hm l (probes X j),Complex.ofReal_re,mixedMoment_map_smul]
  · rw [he]
    exact window_smul hw _

theorem moving_readings (h : Realization S b a z P) (hS : IsRawField S) :
    Readings (componentKernel P) := by
  refine ⟨fun i => (b i).val, fun i => Real.sqrt 2 * (z i).val,
    fun i => Collision.cell (a i),fun i => (in_band (b i).property).1.le,?_⟩
  intro n x hx
  exact h.moving_component hS (fun _ => 0) hx
    (Equator.Magnetic.rounded_limit h.fine tendsto_const_nhds)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
