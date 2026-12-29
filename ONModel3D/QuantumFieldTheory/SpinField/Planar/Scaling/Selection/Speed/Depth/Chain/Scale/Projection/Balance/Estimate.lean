module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Tower.Sum

/-! Subadditivity at the parent wall separates its forcing into
the motion errors, the scalar imbalance and the projected scalar
cost of the uniform-row terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Thermal.Exclusion.Wall.Prediction (Pin)
open UniqueCFT.Report (Law)
open LineDeriv (lineDerivOp)

local notation "Ω" => SpinConfiguration 2

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L l m : ℕ} {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {c : Spacing} {b : Law A} {e : Tag.Gain} {freq H : ℝ}

theorem childMotion_continuous (hS : IsRawField S)
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits)) (L n : ℕ)
    (j : ↥(box m)) (a : A × Tag.Bits) :
    Continuous (fun σ => childMotion ν S p c ψ b e freq K L n j σ a) := by
  let t := Real.log (width L)
  let P := Flow.entrance ν S p c ψ b e freq t
  let V := Flow.motionVelocity ν S p c ψ b e freq t j.val
  have hinput (i : Site) (f : RealTest) : Continuous (fun σ : Ω => fun k : Fin 2 =>
      Seed.input ν S p c k (Seed.shifted i f) t σ) := by
    refine continuous_pi fun k => continuous_const.mul (continuous_const.mul ?_)
    exact (Observation.continuous_sample k (Seed.shifted i f) hS).comp
      (continuous_const.prodMk continuous_id)
  have hV (i : Site) (y : A × Tag.Bits) : Continuous (fun σ => V σ i y) := by
    have hD := ((show AnalyticOnNhd ℝ (fun x => (e.response b b freq x).mass y) Set.univ from
      fun x _ => Flow.analytic b e freq y x).contDiff (n := 1)).continuous_fderiv_apply (by norm_num)
    exact hD.comp ((hinput i ψ).prodMk (hinput i (lineDerivOp (embed j.val) ψ)))
  have hdrive : Continuous (fun σ => Flow.drive K (P σ) (V σ) n 0 a) :=
    continuous_iff_continuousAt.mpr fun σ => Flow.drive_continuous K (P := P) (V := V)
      (fun i y => (Flow.entrance_continuous hS t i y).continuousAt)
      (fun i y => (hV i y).continuousAt) n 0 a
  exact continuous_const.mul (hdrive.comp (continuous_shift _))

theorem uniformFactor_continuous
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits)) {Q : Sensor (A × Tag.Bits) 0 l}
    (hQ : ∀ i a, Continuous (fun σ => (Q.read σ i).mass a)) (j : ↥(box m)) (a : A × Tag.Bits) :
    Continuous (uniformFactor K Q j a) :=
  continuous_const.mul (continuous_finsetSum _ fun y _ => factor_continuous K hQ j y a)

theorem uniformFactor_projected
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits)) {Q : Sensor (A × Tag.Bits) 0 l}
    (hH : 0 < H) (haw : Pin H) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hQ : ∀ i a, Continuous (fun σ => (Q.read σ i).mass a))
    {B : Observable} (hB : Continuous B) (hBsupport : DependsOn B (box l : Set Site))
    (j : ↥(box m)) (a : A × Tag.Bits) :
    Gain.projected (combine m l) (fun σ =>
      B (StatisticalMechanics.shift (Block.center 0 l j.val) σ) * uniformFactor K Q j a σ) ≤
      H * Gain.projected l B := by
  change Gain.projected (combine m l)
    ((B ∘ StatisticalMechanics.shift (Block.center 0 l j.val)) * uniformFactor K Q j a) ≤ _
  have he : uniformFactor K Q j a = fun σ =>
      (∑ y, factor K Q j y a σ) / (Fintype.card (A × Tag.Bits):ℝ) := by
    funext σ
    rw [uniformFactor,div_eq_mul_inv,mul_comm]
  rw [he]
  exact scalar_average K hH haw hl hm hQ hB hBsupport j a

private theorem continuous_sum {ι : Type*} (s : Finset ι) (F : ι → Observable)
    (hF : ∀ i ∈ s, Continuous (F i)) : Continuous (∑ i ∈ s, F i) := by
  rw [show (∑ i ∈ s, F i) = fun σ => ∑ i ∈ s, F i σ by
    funext σ
    rw [Finset.sum_apply]]
  exact continuous_finsetSum s hF

theorem forcing_projected (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (hl : 1 ≤ L)
    (ht : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (hH : 0 < H) (haw : Pin H) (hm : 1 ≤ m)
    (f : I → RealTest) (R : Tag.Vector I → Law A) (g : J → RealTest) (z t : ℝ)
    (B : ℕ → Observable) (U : ↥(box m) → Observable) (n : ℕ)
    (hB : Scalar (radius m L n) (B n)) (hBnext : Scalar (radius m L (n+1)) (B (n+1)))
    (hU : ∀ j, Continuous (U j)) (a : A × Tag.Bits) :
    let K := Mask.update ψ f R e freq g m z t
    let P := source ν hS p c hψ b e freq hl
    let V := start ν S p c ψ b e freq L
    let Q := Gain.stages P m K n
    let W := Gain.stages P m K (n+1)
    let τ (j : ↥(box m)) := StatisticalMechanics.shift (Block.center 0 (radius m L n) j.val)
    let r := radius m L (n+1)
    Gain.projected r (fun σ => forcing P K V B n σ a) ≤
      (∑ j ∈ active ψ f g m, ∑ y, Gain.projected r (fun σ =>
        (childMotion ν S p c ψ b e freq K L n j σ y -
          U j (τ j σ) * (Q.read σ j.val).mass y) * factor K Q j y a σ)) +
      Gain.projected r (fun σ => ((∑ j ∈ active ψ f g m, (B n (τ j σ) + U j (τ j σ))) -
        B (n+1) σ) * (W.read σ 0).mass a) +
      Gain.projected r (B (n+1)) +
      ∑ _j ∈ active ψ f g m, H * Gain.projected (radius m L n) (B n) := by
  intro K P V Q W τ r
  let s := active ψ f g m
  let d₀ := (Fintype.card (A × Tag.Bits):ℝ)⁻¹
  let E (j : ↥(box m)) (y : A × Tag.Bits) : Observable := fun σ =>
    (childMotion ν S p c ψ b e freq K L n j σ y - U j (τ j σ) * (Q.read σ j.val).mass y) *
      factor K Q j y a σ
  let F : Observable := fun σ =>
    ((∑ j ∈ s, (B n (τ j σ) + U j (τ j σ))) - B (n+1) σ) * (W.read σ 0).mass a
  let J₀ (j : ↥(box m)) : Observable := fun σ => B n (τ j σ) * uniformFactor K Q j a σ
  let G : Observable := ∑ j ∈ s, ∑ y, E j y
  let D : Observable := d₀ • B (n+1)
  let C : Observable := (-1:ℝ) • ∑ j ∈ s, J₀ j
  have heq : (fun σ => forcing P K V B n σ a) = G + F + D + C := by
    funext σ
    simpa only [G,F,D,C,E,J₀,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      neg_one_mul,sub_eq_add_neg] using forcing_balance hS hψ hl ht f R g z t B U n σ a
  have hP (i : Site) (y : A × Tag.Bits) : Continuous (fun σ => (P.read σ i).mass y) :=
    Flow.entrance_continuous hS (Real.log (width L)) i y
  have hQ := Gain.stages_continuous P m K hP n
  have hW := Gain.stages_continuous P m K hP (n+1)
  have hτ (j : ↥(box m)) : Continuous (τ j) := continuous_shift _
  have hE (j : ↥(box m)) (y : A × Tag.Bits) : Continuous (E j y) :=
    ((childMotion_continuous hS K L n j y).sub (((hU j).comp (hτ j)).mul (hQ j.val y))).mul
      (factor_continuous K hQ j y a)
  have hsum (j : ↥(box m)) : Continuous (∑ y, E j y) :=
    continuous_sum Finset.univ (E j) (fun y _ => hE j y)
  have hG : Continuous G := continuous_sum s _ (fun j _ => hsum j)
  have hF : Continuous F :=
    ((continuous_finsetSum s fun j _ => (hB.continuous.comp (hτ j)).add
      ((hU j).comp (hτ j))).sub hBnext.continuous).mul (hW 0 a)
  have hJ (j : ↥(box m)) : Continuous (J₀ j) :=
    (hB.continuous.comp (hτ j)).mul (uniformFactor_continuous K hQ j a)
  have hC : Continuous C := continuous_const.smul (continuous_sum s J₀ (fun j _ => hJ j))
  have hD : Continuous D := continuous_const.smul hBnext.continuous
  have hGsize : Gain.projected r G ≤ ∑ j ∈ s, ∑ y, Gain.projected r (E j y) :=
    (Gain.projected_sum r s _ (fun j _ => hsum j)).trans
      (Finset.sum_le_sum fun j _ => Gain.projected_sum r Finset.univ _ (fun y _ => hE j y))
  have hDsize : Gain.projected r D ≤ Gain.projected r (B (n+1)) := by
    have hc : 1 ≤ (Fintype.card (A × Tag.Bits):ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
    have hd₀ : 0 ≤ d₀ := inv_nonneg.mpr (zero_le_one.trans hc)
    dsimp only [D]
    rw [Gain.projected_smul,abs_of_nonneg hd₀]
    exact mul_le_of_le_one_left (Gain.projected_nonneg _ _) (inv_le_one_of_one_le₀ hc)
  have hCsize : Gain.projected r C ≤ ∑ _j ∈ s, H * Gain.projected (radius m L n) (B n) := by
    dsimp only [C]
    rw [Gain.projected_smul,abs_neg,abs_one,one_mul]
    refine (Gain.projected_sum r s J₀ (fun j _ => hJ j)).trans (Finset.sum_le_sum fun j _ => ?_)
    exact uniformFactor_projected K hH haw (radius_pos hl m n) hm hQ hB.continuous hB.support j a
  have hGF := (Gain.projected_add r hG hF).trans (add_le_add hGsize le_rfl)
  have hg := (Gain.projected_add r (hG.add hF) hD).trans (add_le_add hGF hDsize)
  rw [heq]
  exact (Gain.projected_add r ((hG.add hF).add hD) hC).trans (add_le_add hg hCsize)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
