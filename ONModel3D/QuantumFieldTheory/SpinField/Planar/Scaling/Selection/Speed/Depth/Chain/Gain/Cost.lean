module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Wall

/-! Pass from the projected deterministic derivative to each
actual signed output, without an additive defect. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I : Type} [Fintype A] [Fintype I] {l m : ℕ}
    {P : Sensor (A × Tag.Bits) 0 l} {V : Ω → A × Tag.Bits → ℝ} {d H W L Δ ε : ℝ}

theorem projected_cost {F G : Observable} (hl : 1 ≤ l)
    (hf : Continuous F) (hg : Continuous G)
    (he : (∫ σ, |F σ - G σ| ∂(freeCube (reference l)).toMeasure) ≤ ε) :
    projected l F ≤ ε + projected l G := by
  calc
    _ = projected l ((F-G)+G) := by rw [sub_add_cancel]
    _ ≤ projected l (F-G) + projected l G := projected_add _ (hf.sub hg) hg
    _ ≤ _ := add_le_add ((projected_le hl (hf.sub hg)).trans he) le_rfl

theorem Velocity.cost (hv : Velocity l V d) (hP : Tag.Aligned l P.read)
    (hc : ∀ i b, Continuous fun σ => (P.read σ i).mass b)
    (hH : 0 < H) (hp : Pin H) (hm : 1 ≤ m) (hW : 0 ≤ W)
    (w : I → Site → ℝ) (j : I → Fin 2) (T : (I → ℝ) → Law (A × Tag.Bits))
    (hw : ∀ i k, k ∈ box m → |w i k| ≤ W / (width m:ℝ)^3)
    (a : A × Tag.Bits) (hf : Noise.Control (fun x => (T x).mass a) L)
    (hfee : Private.fee (Fintype.card I) L W Δ m * H ≤ ε) :
    let z := (width m:ℝ)^Δ
    let φ := fun x => (T x).mass a
    let K := Draw.step m Tag.mark z w j T
    let Y := Noise.average 0 l m (Tag.average P) z w j 0
    let Z := collect l m w z (Private.marker V ∘ j)
    projected (combine m l) (fun σ => fderiv ℝ φ (Y σ) (Z σ)) ≤ ε*d →
    projected (combine m l) (fun σ => Private.output m K P V σ a) ≤ ε*d + ε*d := by
  intro z φ K Y Z hdet
  have hy : Continuous Y := Noise.average_continuous hP.vector.continuous ..
  have hz : Continuous Z := collect_continuous fun b => hv.vector.continuous (j b)
  have hg : Continuous (fun σ => fderiv ℝ φ (Y σ) (Z σ)) :=
    ((slope_continuous hf).comp hy).clm_apply hz
  have hs := hv.private_error hP hH hp hm hW w j T hw a hf Δ
  have hb : 1 ≤ combine m l := Nat.le_add_right_of_le (Nat.mul_pos hm
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _))
  have he := projected_cost hb
    (Private.output_continuous K hc hv.continuous a) hg hs
  exact he.trans (add_le_add ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right hfee hv.nonneg)) hdet)

theorem wall_total {V : Ω → A → ℝ} {η : ℝ} (hv : ∀ a, Continuous fun σ => V σ a)
    (hη : 0 < η) (hd : 0 ≤ d)
    (hs : ∀ a, projected l (fun σ => V σ a) ≤ η*d + η*d) :
    (∫ σ, ∑ a, |Private.wall l V σ a| ∂(freeCube (reference l)).toMeasure) ≤
      ((Fintype.card A:ℝ)+(Fintype.card A:ℝ)+1)*η*d := by
  rw [Private.wall_mean hv]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun a _ => hs a)).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul,mul_add,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hη.le) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
