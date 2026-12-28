module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.RatioTest
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.PairProduct
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue.Analytic

/-! A dense family of separated tests suffices for the one-sided
ratio comparison. The nearby configurations and the realizing
sequences are allowed to depend on the desired tolerance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Collision (radius_continuous radius_pos)
open FirstZero.Ball (Away analytic_positions)
open Reheat.Reconstruction (favorable pairProduct pairProduct_pos quotient_limit inverted)
open UniqueCFT.Kelvin (positions)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {b : ℕ → Band} {a z : ℕ → Spacing}
  {m : ℕ} {X : Config 2 (m+m)} {Δ : ℝ}

private theorem ratio_continuous (h : Realization S b a z P) (hS : IsRawField S)
    (Δ : ℝ) (hi : Function.Injective X) :
    ContinuousAt (fun Y => Reconstruction.value P Y / pairProduct Δ Y) X := by
  obtain ⟨M, W, hr⟩ := h.reconstructs hS
  obtain ⟨K, hk, ha⟩ := FirstZero.Ball.exists_analytic hr
  have han := Equator.Magnetic.analytic hr.1 hk ha
  have hv : ContinuousAt (Reconstruction.value P) X :=
    tendsto_finsetSum Finset.univ fun l _ =>
      (han _ l X hi).continuousAt.tendsto.const_mul (Heat.Sign.coefficient (Reconstruction.ends m) l)
  have hp : ContinuousAt (pairProduct Δ) X := by
    unfold pairProduct
    refine tendsto_finsetProd Finset.univ fun i _ => ?_
    have hx := Reconstruction.different hi i
    have hu : Continuous (fun Y : Config 2 (m+m) => Y (i.castAdd m) - Y (i.natAdd m)) :=
      (continuous_apply (i.castAdd m)).sub (continuous_apply (i.natAdd m))
    have hc : ContinuousAt (fun Y : Config 2 (m+m) =>
        Interaction.radius (Y (i.castAdd m) - Y (i.natAdd m))) X :=
      (radius_continuous.comp hu).continuousAt
    exact hc.tendsto.rpow_const (p := -2 * Δ) (Or.inl (radius_pos (sub_ne_zero.mpr hx)).ne')
  exact hv.div hp (pairProduct_pos Δ hi).ne'

theorem Realization.favorable_of_dense (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (hi : Function.Injective X) (hz : Away X)
    (hd : ∀ δ > (0 : ℝ), X ∈ closure {Y : Config 2 (m+m) | Function.Injective Y ∧
      ∃ (b' : ℕ → Band) (a' z' : ℕ → Spacing), Realization S b' a' z' P ∧
        ∃ᶠ j in atTop, favorable Y δ (b' j) (a' j)})
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, favorable X ε (b j) (a j) := by
  have hx := (ratio_continuous h hS Δ hi).tendsto
  have hy := (ratio_continuous h hS Δ (inverted hi)).tendsto.comp
    (analytic_positions hz).continuousAt.tendsto
  have hb : Reconstruction.value P X / pairProduct Δ X ≤
      Reconstruction.value P (positions X) / pairProduct Δ (positions X) + ε/2 := by
    apply le_of_tendsto_of_tendsto_of_frequently hx (hy.add_const (ε/2))
    apply (mem_closure_iff_frequently.mp (hd _ (half_pos hε))).mono
    rintro Y ⟨hj, _, _, _, hr, hf⟩
    exact le_of_tendsto_of_tendsto_of_frequently (quotient_limit hr hS hs hj)
      ((quotient_limit hr hS hs (inverted hj)).add_const (ε/2)) hf
  have ht := (quotient_limit h hS hs hi).eventually_lt
    ((quotient_limit h hS hs (inverted hi)).add_const ε)
    (hb.trans_lt (add_lt_add_of_le_of_lt le_rfl (half_lt_self hε)))
  exact ht.mono fun _ h' => h'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
