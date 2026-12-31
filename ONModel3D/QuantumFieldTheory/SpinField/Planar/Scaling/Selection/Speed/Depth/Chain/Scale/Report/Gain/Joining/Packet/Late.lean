module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Driven
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Budget
import Mathlib.Tactic.Positivity

/-! Combine the field term and every driven tangent correction. Only the initial annular prediction uses order four times the final order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction Track fraction shrink shrink_eq within beyond band
  tiled component_mem add_tangent variation_cost)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent)
open Meet.Reading (Hilbert)
open Carrier.Balance (NormLE FixedOn)
open Spectrum (Base Admitted)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n k j r t : ℕ} {q : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {x : Base β K q} {F : Hilbert q}
    {R s : Spacing} {α κ d D c C b B e E : ℝ}
    {H X Z : Field 2 → ℝ} {V : Field 2 → A → ℝ} {Y : ℕ → Field 2 → ℝ}

open Letter.Packet.Field.Annulus (ratio ratio_pos volume volume_pos paid correction_paid)
open Real (exp)

namespace Scene

variable (v : Scene x R κ)

/-- Only the predictions started by this cylinder need a spherical estimate. -/
def Fades (n : ℕ) (F : Hilbert q) (k : ℕ) (α C : ℝ) : Prop :=
  ∀ t : ℕ, 2*((n:ℝ)+1)/(width (extent m t):ℝ) < R.val/2 →
    ∀ Y, Annulus.Track v.μ v.Δ R m Y →
      Prediction v.μ R (mean v.W n (word x n F) ∘ Letter.Packet.Sensor.D v.Δ (extent m t)) (Y 0) →
      ∀ i : ℕ, lpNorm (Y i) ↑(2*k:ℕ) v.μ.toMeasure ≤
        C * (((fraction m).val^α)^i * lpNorm (Y 0) ↑(4*k:ℕ) v.μ.toMeasure)

def damage (m : ℕ) (κ C B d b : ℝ) :=
  C + κ⁻¹ * (B*(1+1/(b-exp (-d)))) * (6+4*(width m:ℝ)^3*C)

theorem damage_one (hκ : 0 < κ) (hC : 1 ≤ C) (hB : 1 ≤ B) (hb : exp (-d) < b) :
    1 ≤ damage m κ C B d b := by
  have hC' := zero_le_one.trans hC
  have hB' := zero_le_one.trans hB
  have hp := sub_pos.mpr hb
  exact hC.trans (le_add_of_nonneg_right (by positivity))

theorem late (hk : 2 ≤ k) (hκ : 0 < κ) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hb : max (exp (-d)) (ratio m α) < b)
    (hd : Packet.Damped v.μ v.u β (G v.Δ K v.W) k d B)
    (h : Admitted x F) (hf : FixedOn x.strict n F) (hs : v.Fades n F k α C)
    (ht : 2*((n:ℝ)+1)/(width (extent m t):ℝ) < R.val/2)
    (hv : NormLE q (4*k) D F) (i : ℕ) :
    lpNorm ((x.step^(t+1+i)) F) k q.toMeasure ≤
      damage m κ C B d b * (b^i * (volume m t * D)) := by
  have hC₀ := zero_le_one.trans hC
  have hD := lpNorm_nonneg.trans hv.2
  let E := 6+4*(width m:ℝ)^3*C
  have hE : 6 ≤ E := le_add_of_nonneg_right (by positivity)
  have hE₀ : 0 ≤ E := (by norm_num : (0:ℝ) ≤ 6).trans hE
  obtain ⟨Y,V,hy,hp,h₀,hinit⟩ := v.initial h hf ht
  let M := volume m t * D
  have hM : 0 ≤ M := mul_nonneg (volume_pos _ _).le hD
  have hc (j : ℕ) : lpNorm (Y j) ↑(2*k:ℕ) v.μ.toMeasure ≤
      C * (((fraction m).val^α)^j * D) :=
    (hs t ht Y hy hp j).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hinit (4*k) (by omega)).1.trans hv.2)
        (pow_nonneg (Real.rpow_nonneg (fraction m).property.le _) _)) hC₀)
  obtain ⟨U,Z,hu,hz,hN,he,hstage⟩ := h₀.track hy
  have hi : lpNorm (Variation (U 0)) ↑(2*k:ℕ) v.μ.toMeasure ≤ E*M := by
    rw [hu]
    refine (hinit (2*k) (by omega)).2.trans ?_
    rw [mul_assoc]
    have hb' : NormLE q (2*k) D F := Carrier.lp_exponent (by omega) hv
    exact mul_le_mul hE (mul_le_mul_of_nonneg_left hb'.2 (volume_pos _ _).le)
      (mul_nonneg (volume_pos _ _).le lpNorm_nonneg) hE₀
  have hu' := forced v.contract hd hB hk (ratio_pos m α).le hb U Z (E*M) (mul_nonneg hE₀ hM)
    (hu.symm ▸ h₀.tangent) hi hz
    (fun j => (hN j (2*k) (by omega)).trans (correction_paid t j hD (hc j))) he
  have hl : lpNorm (Y i) k v.μ.toMeasure ≤ lpNorm (Y i) ↑(2*k:ℕ) v.μ.toMeasure :=
    ENNReal.toReal_mono ((hy.local i).mem _ _).ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast show k ≤ 2*k by omega))
  have hp' : volume m (t+i) * lpNorm (Y i) k v.μ.toMeasure ≤ b^i * (C*M) :=
    (paid t i (hl.trans (hc i))).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ratio_pos m α).le (max_lt_iff.mp hb).2.le i) (mul_nonneg hC₀ hM))
  refine ((hstage i).bound (hy.local i) hk hκ).trans ?_
  refine (add_le_add hp' (mul_le_mul_of_nonneg_left (hu' i) (inv_nonneg.mpr hκ.le))).trans_eq ?_
  unfold damage E M
  ring

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
