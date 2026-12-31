module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Order

/-! A prescribed integer moment has the full high-band rate on one common neighborhood of stationary laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Heat

open Letter.Packet
open Letter.Packet.Field.Annulus (Local Prediction Track within beyond band fraction shrink shrink_eq shrink_small
  fraction_unit double double_small shrink_double pair_ae)
open Stress.Insertion.Radial (Band UnitRadius flow flow_one flow_mul flow_symm band_invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Filter Network.Flow
open Letter.Packet.Field (reserve rate)

variable {G : Reference.Source} {r R t : Spacing} {α : ℝ}
    {X Y : Field 2 → ℝ} {m : ℕ}

def Decay (s : Data Q K Δ) (hg : Reference.Generates G Q) (R : Spacing)
    (m : ℕ) (α : ℝ) (p : ℕ) (D : ℝ) : Prop :=
  Recovery.Separation.Conditional Q (within 0 R.val) (beyond 0 R.val) (band 0 R.val) →
    ∀ Y, ∀ h : Letter.Packet.Field.Annulus.Track Q Δ R m Y, Fades s hg h.first α → ∀ n,
      lpNorm (Y n) p Q.toMeasure ≤
        D * (((fraction m).val ^ α)^n * lpNorm (Y 0) p Q.toMeasure)

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated] [l.NeBot]
    {k : I → Kernel 2} {δ : I → ℝ} {P : I → FieldLaw 2} {U : I → Reference.Source}

def Uniform (l : Filter I) (P : I → FieldLaw 2) (k : I → Kernel 2) (δ : I → ℝ)
    (R : Spacing) (m : ℕ) (α : ℝ) (p : ℕ) : Prop :=
  ∃ D ≥ (1:ℝ), ∀ᶠ i in l, ∀ (v : Data (P i) (k i) (δ i))
    {G : Reference.Source} (hg : Reference.Generates G (P i)), Decay v hg R m α p D

theorem next {p : ℕ} (s : Spectrum Q Δ)
    (hf : ∀ᶠ i in l, Reference.Generates (U i) (P i) ∧ Data (P i) (k i) (δ i))
    (hb : CompactBound l k δ) (hm : Fourth l P) (ha : Arbitrary l k δ Q Δ)
    (h : Uniform l P k δ R m α (p-1)) (hw : 2 < (width m:ℝ)) (hp : 3 ≤ p) :
    Uniform l P k δ R m α p := by
  let a := (fraction m).val ^ α
  have hv : 0 < a := Real.rpow_pos_of_pos (fraction m).property _
  have hp' : 0 < p := by omega
  have he : 0 < tolerance p (a/2) := by unfold tolerance; positivity
  obtain ⟨L,_,hL⟩ := gap s hf hb hm ha (double_small hw) he
  let C := cost p (a/2) L
  have hC : 0 ≤ C := by unfold C cost; positivity
  obtain ⟨D,hD,hD'⟩ := h
  obtain ⟨B,hB,hb⟩ := reserve hp' (half_pos hv).le (half_lt_self hv) (C * (D * a)^p)
  refine ⟨B,hB,?_⟩
  filter_upwards [hD',hL] with i hd hl v G hg hs Y hy hx
  have hu : Gap v (double m) (tolerance p (a/2)) L := hl v
  let μ := (P i).toMeasure
  let X := fun n => lpNorm (Y n) p μ
  have ht : lpNorm (Y 0) ↑(p-1:ℕ) μ ≤ lpNorm (Y 0) p μ :=
    ENNReal.toReal_mono (hy.first.mem _ _).ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast Nat.sub_le p 1))
  refine rate hp' (half_pos hv).le hv.le hB hb X (fun _ => lpNorm_nonneg)
    lpNorm_nonneg (le_mul_of_one_le_left lpNorm_nonneg hB) (fun n => ?_)
  have hc := order v hg hp (half_pos hv) hu (hy.scaled n) (hy.next n)
  dsimp only at hc
  rw [hy.norm v.covariance] at hc
  change _ ≤ _ + C * _ at hc
  refine hc.trans (add_le_add_right ?_ _)
  rw [mul_assoc C,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg
    ((hd v hg hs Y hy hx (n+1)).trans ?_) p) hC
  rw [pow_succ',mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (pow_nonneg hv.le _)) hv.le) (zero_le_one.trans hD)

theorem decay (s : Spectrum Q Δ)
    (hf : ∀ᶠ i in l, Reference.Generates (U i) (P i) ∧ Data (P i) (k i) (δ i))
    (hb : CompactBound l k δ) (hm : Fourth l P) (ha : Arbitrary l k δ Q Δ)
    (hw : 2 < (width m:ℝ)) (hα : 0 ≤ α) (p : ℕ) (hp : 2 ≤ p) :
    Uniform l P k δ R m α p := by
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨(2:ℝ)^α,Real.one_le_rpow (by norm_num) hα,.of_forall ?_⟩
    intro i v G hg hs Y hy hx n
    simpa only [Nat.cast_ofNat] using second hy hs hα hx n
  | succ p hp ih => exact next s hf hb hm ha ih hw (by omega)

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
