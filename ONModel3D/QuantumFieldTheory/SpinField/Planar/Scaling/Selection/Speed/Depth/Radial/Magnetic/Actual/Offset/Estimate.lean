module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Estimate

/-! Recover the density estimate on any subset of the translated
cube by pulling the normalized test back to the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Finset Reference
open Meet.Reading (project total)
open Meet.Reading.Orbit renaming weight → stageWeight
open Word.Density (weight_nonneg Estimate)
open Reverse (normAt normAt_nonneg)
open Window (coefficient)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N t b n k : ℕ} {q : Letters A} {S : Finset Site} {f : Reverse.Test A N}
open Meet.Detection (signal)
open Meet.Resolvent (Sequence)
open Meet.Posterior (Base)

variable [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {u : Base ℕ X (Test.Dual A)} {s : ℕ} {i : ℤ} {C : ℝ}
    {W : ℤ → Reference.Expansion ℕ A X}


open Integrability (Allowed allowed_cut divisor divisor_ge restrict_one expand)
open Translate (place)
open Chain.Scale.Report.Gain.Carrier.Balance (atSite atSite_inj crop)
local notation "τ" => StatisticalMechanics.move
variable {B L M : ℕ} {w : Site}

omit [Nonempty A] in
theorem price_point (hq : ∀ S x, 0 < entries q S x)
    (hp : ∀ f : Reverse.Test A N, Based q t b B L f → ‖coefficient W k s i N f‖ ≤ C)
    (v : Fin (k+1) → X) (hv : ∀ j, ‖v j‖ ≤ 1)
    (hf : ∀ x, |f x| ≤ 1)
    (hshift : ∀ c : ℝ, Allowed q t b (c • f) → Based q t b B L (c • f)) (n : ℕ) :
    stageWeight t n * |coefficient W k s i N f v| ≤ C * divisor q t b n f := by
  let a := stageWeight t n / divisor q t b n f
  have hd := zero_lt_one.trans_le (divisor_ge q t b n f)
  have ha : 0 ≤ a := div_nonneg (weight_nonneg ..) hd.le
  have he : coefficient W k s i N (a • f) = a • coefficient W k s i N f := by
    simp only [coefficient,Pi.smul_apply,smul_sum,smul_smul,smul_eq_mul]
  have hb := hp _ (hshift a (allowed_cut hq hf t b n))
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] at hb
  have hm : |coefficient W k s i N f v| ≤ ‖coefficient W k s i N f‖ :=
    (Real.norm_eq_abs _).symm.trans_le (((coefficient W k s i N f).le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun j _ => hv j))))
  have hu := (mul_le_mul_of_nonneg_left hm ha).trans hb
  unfold a at hu
  rwa [div_mul_eq_mul_div,div_le_iff₀ hd] at hu

theorem estimate (hq : ∀ S x, 0 < entries q S x)
    (hp : ∀ f : Reverse.Test A N, Based q t b B L f →
      ‖coefficient ((Test.tests A).cylinders.words u r) k s i N f‖ ≤ C)
    (hh : Homogeneous q)
    (hm : M ≤ room B L) (hw : w ∈ box (spread B L)) (hi : τ w (box M) ⊆ box N)
    (hs : S ⊆ τ w (box M)) (v : Fin (k+1) → X) (hv : ∀ j, ‖v j‖ ≤ 1) :
    Estimate (entries q S) (fun x =>
      (Test.tests A).cylinders.words u r i S x s (k+1) v / entries q S x) t b C C := by
  intro n f hf
  let h := hs.trans hi
  let j : ↥S → ↥(box M) := fun x => (StatisticalMechanics.moveIndex w (box M)).symm
    ⟨x.val,hs x.property⟩
  let g : Reverse.Test A M := fun y => f (y ∘ j)
  have hg : f ∘ project h = place hi g := by
    funext y
    exact congrArg f (funext fun x => congrArg y (Subtype.ext (congrArg Subtype.val
      ((StatisticalMechanics.moveIndex w (box M)).apply_symm_apply ⟨x.val,hs x.property⟩)).symm))
  have he := price_point hq hp v hv (f := f ∘ project h) (fun _ => hf _) (fun c hc => by
    refine Or.inr ⟨M,hm,w,hw,hi,c • g,?_,by rw [hg,map_smul]⟩
    obtain ⟨a,ha,hf',hl⟩ := hc
    rw [hg,← map_smul,Translate.norm_place hq hh one_pos] at hl
    refine ⟨a,ha,fun x => ?_,hl⟩
    let y : ↥(box N) → A := Function.extend (atSite hi) x (Classical.arbitrary _)
    have hy : crop hi y = x := funext fun i => (atSite_inj hi).extend_apply x _ i
    have ht := hf' y
    rw [hg,← map_smul,Translate.place_apply,Function.comp_apply,hy] at ht
    exact ht) n
  rw [← expand,divisor,restrict_one hq,mul_add,mul_one,add_comm C] at he
  refine le_trans (le_of_eq ?_) he
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [mul_div_cancel₀ _ (hq S x).ne',mul_comm]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
